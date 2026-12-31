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
const zip=join(out,paper.source)
execFileSync('unzip',['-tq',zip],{stdio:'pipe',maxBuffer:32*1024*1024})
const prefix='yoneda-qgct/'
const contents=execFileSync('unzip',['-Z1',zip],{encoding:'utf8',maxBuffer:32*1024*1024}).trim().split('\n')
assert(contents.every(p=>p.startsWith(prefix)&&!/\/(?:\.work|\.lake|\.env[^/]*|\.git|node_modules|\.{2})\//.test(p)))
for(const p of ['lean/QGCT.lean','verification/compare.py','verification/SatVolume.lean','verification/matrix.py','website/package.json','Makefile','paper/main.tex','paper/main.pdf']){
  assert(contents.includes(prefix+p),'Missing archive file '+p)
}
for(const file of paper.receipts) {
  const data=readFileSync(join(out,file.href))
  assert.equal(createHash('sha256').update(data).digest('hex'),file.sha256)
  assert.deepEqual(execFileSync('unzip',['-p',zip,prefix+file.href.slice(1)]),data,
    'Report in archive differs from the download '+file.href)
  assert.equal(JSON.parse(data).source_sha256,file.source)
}
const zipped=execFileSync('unzip',['-p',zip,prefix+'paper/main.pdf'],{maxBuffer:64*1024*1024})
assert.equal(createHash('sha256').update(zipped).digest('hex'),paper.pdfSha256,
  'Commit the paper and its matching PDF before exporting the site')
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
    for(const [i,n] of ['0','2','4','5,862'].entries()){
      const button=page.getByRole('button',{name:n,exact:true})
      await button.click()
      await page.getByText('Rank ≥ '+(i+1),{exact:true}).waitFor()
      assert.equal(await button.getAttribute('aria-pressed'),'true')
      assert.equal(await page.locator('td.diag:not(.faint)').count(),i+1)
    }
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
    for(const [target,bound] of [['62.5%',16],['75%',64],['87.5%',144],['100%',256]]){
      const button=register.getByRole('button',{name:target,exact:true})
      await button.click()
      await register.getByText(String(bound),{exact:true}).waitFor()
      assert.equal(await button.getAttribute('aria-pressed'),'true')
      const side=Number(await register.locator('rect[data-side]').getAttribute('data-side'))
      assert.equal(side**2,bound)
      assert.equal(await register.getByRole('img').getAttribute('aria-label'),bound+' of 256 dimensions required by the lower bound')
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
    assert.equal(await guide.getByRole('link',{name:'GitHub',exact:true}).getAttribute('href'),paper.repository)
    const menu=page.locator('#chapters')
    await menu.locator('summary').click()
    assert(await menu.locator('nav').isVisible())
    await menu.locator('nav a[href$="/fourth/"]').click()
    await page.waitForURL('**/fourth/')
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
