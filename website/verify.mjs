import { strict as assert } from 'node:assert'
import { createReadStream, existsSync, readFileSync, readdirSync, statSync } from 'node:fs'
import { createServer } from 'node:http'
import { extname, join, resolve, sep } from 'node:path'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { chromium } from 'playwright'

const out=resolve('out'), root='http://localhost'
const files=readdirSync(out,{recursive:true}).filter(name=>statSync(join(out,name)).isFile())
const paper=JSON.parse(readFileSync('generated/paper.json','utf8'))
const sections=JSON.parse(readFileSync('out/sections.json','utf8'))
assert.deepEqual(JSON.parse(readFileSync('out/papers.json','utf8')),[paper])
for(const [name,sha] of [[paper.pdf,paper.pdfSha256],[paper.source,paper.zipSha256]]){
  const hash=createHash('sha256').update(readFileSync(join(out,name))).digest('hex')
  assert.equal(hash,sha,'Wrong file hash '+name)
}
const extension=JSON.parse(readFileSync(join(out,'verification/extension-receipt.json'),'utf8'))
assert.equal(extension.theorems.length, paper.extensionStatements)
assert(extension.theorems.includes('YonedaAI.strict_readout'))
const readme=readFileSync('../README.md','utf8')
const listed=readme.match(/\[(\d+) supplementary modules\]\(verification\/supplement\)/)
assert(listed,'Missing README module count')
assert.equal(Number(listed[1]),extension.supplements.length)
const pdfText=execFileSync('pdftotext',['-layout',join(out,paper.pdf),'-'],{encoding:'utf8',maxBuffer:8*1024*1024})
const statements=readFileSync(join(out,'lean/Results.lean'),'utf8')
const constants=new Set(statements.split(':= by')[0].match(/\b\d{6,}\b/g))
assert.equal(constants.size,2,'First-column theorem lost its exact thresholds')
assert.deepEqual(paper.firstSizes,[...constants])
for(const value of constants) assert(pdfText.includes(value),'Missing exact threshold in PDF '+value)
assert(/We prove partial results toward P\s*(?:≠|\u0338=|=\u0338)\s*NP/.test(pdfText),'Missing scope in PDF')
// Take all four examples from the paper and check strict rounding independently.
const example=pdfText.replace(/\s+/g,' ').match(/family of (\d+) supports requires total dimension at least (\d+), (\d+) and (\d+) for success probabilities (\d+\/\d+), (\d+\/\d+) and (\d+\/\d+), respectively\. Perfect recovery costs exactly (\d+)/)
assert(example,'Missing parity examples in PDF')
const nSupports=Number(example[1])
assert.equal(nSupports,Number(example[8]))
const readout=example.slice(5,8).map((p,i)=>{
  const [num,den]=p.split('/').map(Number)
  const bound=Math.floor(nSupports*(2*num-den)**2/den**2)+1
  assert.equal(bound,Number(example[i+2]),'Strict dimension bound at '+p)
  return [100*num/den+'%',bound,Math.ceil(Math.log2(bound))]
})
readout.push(['100%',nSupports,Math.ceil(Math.log2(nSupports))])
for(const module of extension.supplements) {
  const name=module.split('.').at(-1)+'.lean'
  assert.equal(paper.leanFiles[name],'verification/supplement/'+name)
}
const zip=join(out,paper.source)
execFileSync('python3',['-B','-m','website.audit',zip,paper.revision,'--out',out],{cwd:'..'})
console.log('Checked',paper.receipts.length,'records and',Object.keys(paper.leanFiles).length,'Lean files against the released archive.')
const html=new Map(), missing=new Set()
const pathFor=p=>decodeURIComponent(p).replace(/^\/+/,'').replace(/(^|\/)$/, '$1index.html')
let refs=0,math=0
for(const name of files.filter(f=>f.endsWith('.html'))){
  const text=readFileSync(join(out,name),'utf8').replace(/<script\b[^>]*>[\s\S]*?<\/script>/gi,'')
  const ids=[...text.matchAll(/\sid="([^"]+)"/g)].map(x=>x[1])
  if(new Set(ids).size!==ids.length)missing.add(name+' · duplicate id '+ids.find((x,i)=>ids.indexOf(x)!==i))
  if(/class="katex-error"|<img(?![^>]*\salt=")/i.test(text))missing.add(name+' · math or image')
  math+=(text.match(/class="katex"/g)||[]).length
  html.set(name,{ids:new Set(ids),text})
}
const known=new Set(files)
for(const [name,{text}] of html) {
  for(const m of text.matchAll(/\s(?:href|src)="([^"]+)"/g)){
    const url=new URL(m[1].replaceAll('&amp;','&'),root+'/'+name)
    if(url.origin!==root && url.origin!==paper.url)continue
    refs++
    const dest=pathFor(url.pathname), id=decodeURIComponent(url.hash.slice(1))
    if(!known.has(dest))missing.add(name+' → '+dest)
    else if(id && html.has(dest) && !html.get(dest).ids.has(id))
      missing.add(name+' → '+dest+'#'+id)
  }
}
for(const {href,page} of sections){
  assert(html.has(pathFor(href)),href)
  assert(page>=1 && page<=paper.pages,href+' · PDF page number')
}
console.log(html.size+' HTML files, '+refs+' internal references, '+math+' formulas, '+missing.size+' errors')
if(missing.size)console.error([...missing].slice(0,30).join('\n'))
const mime={'.html':'text/html; charset=utf-8','.js':'text/javascript','.css':'text/css',
  '.svg':'image/svg+xml','.png':'image/png','.webp':'image/webp','.woff2':'font/woff2','.json':'application/json'}
const server=createServer((req,res)=>{
  const name=pathFor(new URL(req.url,root).pathname), file=resolve(out,name)
  if(!file.startsWith(out+sep)||!known.has(name)){res.writeHead(404).end();return}
  res.writeHead(200,{'Content-Type':mime[extname(name)]||'application/octet-stream'})
  createReadStream(file).pipe(res)
})

const options=process.env.CHROME_EXECUTABLE ? {executablePath:process.env.CHROME_EXECUTABLE} :
  (existsSync(chromium.executablePath()) ? {} : {channel:'chrome'})
const browser=await chromium.launch({headless:true,...options})
try {
  await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve))
  const origin='http://127.0.0.1:'+server.address().port
  const newPage=async width=>{
    const page=await browser.newPage({viewport:{width,height:850}})
    page.on('pageerror',e=>missing.add(e.message.slice(0,220)))
    page.on('response',r=>{if(r.status()>=400)missing.add(r.status()+' '+r.url())})
    page.setDefaultTimeout(6000)
    return page
  }
  async function open(page,path){
    const r=await page.goto(origin+path)
    assert.equal(r.status(),200,path)
    await page.evaluate(()=>document.fonts.ready)
    const layout=await page.evaluate(()=>({
      width:document.documentElement.scrollWidth-innerWidth,
      headings:document.querySelectorAll('h1').length,
      failed:[...document.images].filter(e=>e.complete&&e.naturalWidth===0).map(e=>e.src),
      tex:[...document.querySelectorAll('article p')].map(p=>p.innerText.match(/\\(?:begin|end|[a-z]{3,})\b/)?.[0]).filter(Boolean)
    }))
    if(layout.width>1||layout.failed.length||layout.headings!==1||layout.tex.length)missing.add(path+' '+JSON.stringify(layout))
  }
  for(const width of [1360,375,320]){
    const page=await newPage(width)
    await open(page,'/')
    const github = page.getByRole('link',{name:'GitHub',exact:true})
    assert(await github.isVisible())
    assert.equal(await github.getAttribute('href'),paper.repository)
    assert.equal(await page.getByRole('link',{name:'alphaXiv',exact:true}).getAttribute('href'),paper.alphaxiv)
    assert.equal(await page.getByRole('link',{name:'Lean ZIP',exact:true}).getAttribute('href'),paper.source)
    const demo=page.locator('.labels')
    const label=demo.locator('.formula-demo span').first()
    assert.equal(await label.textContent(),'x69')
    assert.equal(await demo.locator('strong').textContent(),'Contradiction')
    for(const [i,number] of [68,70,66].entries()){
      const bit=demo.getByRole('button',{name:'Toggle bit '+(i+1)})
      await bit.click()
      await page.waitForFunction(id=>document.querySelector('.formula-demo span')?.textContent==='x'+id,number)
      assert.equal(await demo.locator('strong').textContent(),'Contradiction')
    }
    await demo.getByRole('button',{name:'Flip the final sign'}).click()
    await demo.getByText('Satisfiable',{exact:true}).waitFor()
    assert.equal(await label.textContent(),'x66')
    for(const [i,n] of ['0','2','4','5','118'].entries()){
      const button=page.locator('#table').getByRole('button',{name:n,exact:true})
      await button.click()
      await page.getByText((n==='118'?'Rank ≥ ':'Rank = ')+(i+1),{exact:true}).waitFor()
      assert.equal(await button.getAttribute('aria-pressed'),'true')
      assert.equal(await page.locator('td.diag:not(.faint)').count(),i+1)
      if(n==='5') {
        const words=await page.locator('#table .plottext code').allTextContents()
        assert.deepEqual(words,['10100','101000'])
        for (const word of words) assert(pdfText.includes(word),'Missing worked example in PDF')
      }
      const exact=page.locator('#table .exact-size strong')
      if(i<2)assert.equal(await exact.textContent(),paper.firstSizes[i])
      else assert.equal(await exact.count(),0)
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
    }
    assert.equal(paper.receipts.length,4)
    if(paper.receipts.length){
      const list=page.locator('#verification')
      await list.locator('summary').click()
      for(const r of paper.receipts){
        assert(await list.locator('a[href="'+r.href+'"]').isVisible())
        assert(await list.getByText(r.cmd,{exact:true}).isVisible())
      }
      await list.locator('summary').click()
    }
    const register=page.locator('#register')
    for(const [target,bound,bits] of readout){
      const button=register.getByRole('button',{name:target,exact:true})
      await button.click()
      await register.getByText(String(bound),{exact:true}).waitFor()
      assert.equal(await button.getAttribute('aria-pressed'),'true')
      const side=Number(await register.locator('rect[data-side]').getAttribute('data-side'))
      assert.equal(side,16*(Number.parseFloat(target)*2/100-1))
      const extra=register.locator('rect[data-extra]')
      assert.equal(await extra.count(),Number(side<16))
      assert.equal(side**2+await extra.count(),bound)
      if(side<16){
        assert.equal(await extra.getAttribute('x'),String(16*side))
        assert.equal(await extra.getAttribute('y'),'240')
        assert(await register.getByText('gold cell',{exact:true}).isVisible())
        assert((await register.locator('.register-note').textContent()).includes(bits+' qubits'))
      }else assert((await register.locator('.register-note').textContent()).startsWith('Eight qubits'))
      assert.equal(await register.getByRole('img').getAttribute('aria-label'),bound+' of '+nSupports+' dimensions required by the lower bound')
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
    }
    const results=page.locator('.claims details')
    for(let n=0;n<await results.count();n++){
      const item=results.nth(n)
      if(!await item.evaluate(x=>x.open))await item.locator('summary').click()
      assert.equal(await item.locator('a').count(),2)
      assert(await item.locator('a').last().isVisible())
    }
    await page.getByRole('link',{name:'Read the paper',exact:true}).click()
    await page.waitForURL(origin+paper.href)
    const guide = page.locator('.guide')
    assert(await guide.getByText('What this proves about P versus NP').isVisible())
    assert((await guide.innerText()).includes('at least five'))
    assert.equal(await guide.getByRole('link',{name:'GitHub',exact:true}).getAttribute('href'),paper.repository)
    const menu=page.locator('#chapters')
    await menu.locator('summary').click()
    assert(await menu.locator('nav').isVisible())
    await menu.locator('nav a[href$="/fifth/"]').click()
    await page.waitForURL('**/fifth/')
    await page.locator('[id="th:fifth"]').waitFor()
    const rendered=await page.locator('main').textContent()
    for(const value of constants)assert(rendered.includes(value),'Missing threshold in HTML '+value)
    assert.equal(await page.locator('[id="sec:block-example"]').count(),1)
    assert(rendered.includes('prefix_mistakes'),'Missing program error example')
    if(width<400){
      const eq=page.locator('.statement .math.display').first()
      assert.equal(await eq.getAttribute('tabindex'),'0')
      await eq.focus()
      await page.keyboard.press('End')
      await page.waitForFunction(()=>{
        const el=document.querySelector('.statement .math.display')
        return el.scrollLeft>0 && el.scrollLeft + el.clientWidth >= el.scrollWidth-1
      })
      assert(await eq.evaluate(el=>parseFloat(el.style.getPropertyValue('--visible-width'))<100))
    }
    await page.close()
  }
  const pending=[...sections]
  await Promise.all([0,1,2].map(async()=>{
    const page=await newPage(360)
    while(pending.length)await open(page,pending.shift().href)
    await page.close()
  }))
  console.log('Tested buttons, reading navigation, downloads and '+sections.length+' paper pages.')
  if(missing.size)throw Error([...missing].slice(0,50).join('\n'))
} finally {
  await browser.close()
  server.close()
}
