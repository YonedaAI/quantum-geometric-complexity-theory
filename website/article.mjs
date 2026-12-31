// Generate cross references without ever rewriting the published PDF.
import { mkdirSync, readFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import { JSDOM } from 'jsdom'
import createDOMPurify from 'dompurify'
import katex from 'katex'

const read = f => readFileSync(f, 'utf8')
const paper = f => read('../paper/' + f)
const main = paper('main.tex')
const dir = '../.work/reader'
mkdirSync(dir, {recursive: true})
execFileSync(process.env.LATEXMK || 'latexmk',
  ['-pdf', '-interaction=nonstopmode', '-halt-on-error', '-outdir=' + dir, 'main.tex'],
  {cwd: '../paper', maxBuffer: 16 * 1024 * 1024})
const pages = path => execFileSync('pdftotext', ['-layout', path, '-'], {maxBuffer: 8 * 1024 * 1024})
if (!pages(dir + '/main.pdf').equals(pages('../paper/main.pdf')))
  throw Error('The rebuilt paper and the published PDF differ in text or pagination.')
const aux = read(dir + '/main.aux')
const macro = Object.fromEntries([...main.matchAll(/^\\newcommand\{(\\[A-Za-z]+)\}\{(.+)\}$/gm)].map(m => [m[1],m[2]]))
for (const m of main.matchAll(/^\\DeclareMathOperator\{(\\[A-Za-z]+)\}\{(.+)\}$/gm))
  macro[m[1]] = '\\operatorname{' + m[2] + '}'
const labels = {}, cites = {}, files = []
for (const m of aux.matchAll(/^\\newlabel\{([^}@]+)\}\{\{([^}]+)\}\{([^}]+)\}/gm))
  labels[m[1]] = { no:m[2], page:+m[3] }
for (const m of aux.matchAll(/^\\bibcite\{([^}]+)\}\{([^}]+)\}/gm)) cites[m[1]]=m[2]
for (const [,part] of main.matchAll(/^\\input\{([\w-]+)\}/gm)) {
  const src=paper(part+'.tex')
  if (part === 'references')
    files.push({part, src:'\\section{References}\n'+src.slice(src.indexOf('\\bibitem')).replace('\\end{thebibliography}','')})
  else if (/^\\section\{/.test(src)) files.push({part,src})
  else files.at(-1).src += '\n'+src
}
for (const chapter of files) {
  chapter.href = '/papers/shared-circuits/'+chapter.part+'/'
  const title = chapter.src.match(/^\\section\{(.+?)\}(?:\\label\{([^}]+)\})?/)
  if(!title) throw Error(chapter.part)
  chapter.label = title[2] || 'bibliography'
  chapter.num = labels[chapter.label]?.no || ''
  chapter.page = labels[chapter.label]?.page
  chapter.title = title[1].replaceAll('~',' ').replaceAll('---','—').replaceAll('--','–')
  for(const m of chapter.src.matchAll(/\\label\{([^}]+)\}/g)) {
    if(!labels[m[1]]) throw Error('Missing TeX label '+m[1])
    labels[m[1]].href = chapter.href+'#'+m[1]
  }
}
const types = {th:'Theorem',thm:'Theorem',lem:'Lemma',eq:'Equation',sec:'Section',fig:'Figure',cor:'Corollary',def:'Definition',prop:'Proposition',rem:'Remark'}
function ref(label,eq=false) {
  const i = labels[label.trim()]
  if(!i?.href) throw Error('Unresolved reference '+label)
  const text = eq?'('+i.no+')':types[label.trim().split(':')[0]]+'~'+i.no
  return '\\href{'+i.href+'}{'+text+'}'
}
const mathErrors=new Map()
function maths(formula,display) {
  const src = formula.replaceAll('\\nonumber','').replaceAll('\\notag','')
    .replace(/\\label\{[^}]+\}/g,'').replace(/\\begin\{align\*?\}/g,'\\begin{aligned}')
    .replace(/\\end\{align\*?\}/g,'\\end{aligned}')
    .replace(/\\(?:begin|end)\{equation\}/g,'').trim()
  try{
    return katex.renderToString(src,{displayMode:display,macros:{...macro},strict:'ignore',trust:false,throwOnError:true})
  }catch(err){
    const key=err.message.split(' at position')[0]
    if(!mathErrors.has(key)) mathErrors.set(key,src.slice(0,190))
    return '<span class="math-error">Check equation</span>'
  }
}
const dom = new JSDOM()
const purify = createDOMPurify(dom.window)
const document = dom.window.document
function pandoc(input) {
  const out=execFileSync('pandoc',['--from=latex','--to=html5','--math-method=mathjax','--wrap=none'],{
    input, encoding:'utf8',maxBuffer:12*1024**2})
  return purify.sanitize(out,{USE_PROFILES:{html:true},ADD_ATTR:['id']})
}
function convert(input) {
  const ids=[]
  let theoremNo=0
  const stamp = tag => {
    ids.push(tag)
    return '\n\nQGCTANCHOR'+ids.length+'END\n\n'
  }
  // For equation numbers keep labels out of the math parser.
  const pre=input
    .replace(/\\begin\{figure\}[\s\S]*?\\end\{figure\}/g, fig=>{
      const caption = fig.match(/\\caption\{(.+?)\}\n/)[1]
      const label=fig.match(/\\label\{(.+?)\}/)[1]
      return stamp('<figure id="'+label+'"><img src="/matching.svg" alt="The source labels o, a₁, a₂, a₃ and i match the reference labels a₃, o, a₁, a₂ and i respectively."><figcaption>')+'\\textbf{Figure '+labels[label].no+'.} '+caption+stamp('</figcaption></figure>')
    })
    .replace(/\\begin\{(align|equation)\}([\s\S]*?)\\end\{\1\}/g,(str,env,body)=>{
      const tags=[...body.matchAll(/\\label\{([^}]+)\}/g)]
      const marks=tags.map(m=>'<span id="'+m[1]+'"></span>').join('')
      const nums=tags.map(m=>'('+labels[m[1]].no+')').join(' ')
      return stamp('<div class="formula">'+marks)+str.replace(/\\label\{[^}]+\}/g,'')+stamp('<span class="eqno">'+nums+'</span></div>')
    })
    .replace(/\\begin\{(theorem|definition|lemma|corollary|remark|proposition)\}(?:\[([^\]]*)\])?\s*(?:\\label\{([^}]+)\})?/g, (_,what,caption,key)=>{
      theoremNo++
      return stamp('<div class="statement"'+(key?' id="'+key+'"':'')+'>')+
        '\\textbf{'+what[0].toUpperCase()+what.slice(1)+(key?' '+labels[key].no:'')+(caption?' ('+caption+')':'')+'.} '
    })
    .replace(/\\end\{(?:theorem|definition|lemma|corollary|remark|proposition)\}/g,()=>stamp('</div>'))
    .replace(/\\begin\{proof\}(?:\[([^\]]*)\])?/g,(_,head)=>stamp('<div class="proof">')+'\\textit{'+(head||'Proof')+'.} ')
    .replace(/\\end\{proof\}/g,()=>stamp('</div>'))
    .replace(/\\bibitem\{([^}]+)\}/g,(_,name)=>stamp('<span class="reference" id="ref-'+name+'"></span>')+'\\textbf{['+cites[name]+']} ')
    .replace(/\\archive\{([^}]+)\}/g,'\\href{https://arxiv.org/abs/$1}{arXiv:$1}')
    .replace(/\\paperdoi\{([^}]+)\}/g,'\\href{https://doi.org/$1}{doi:$1}')
    .replace(/\\(?:cref|eqref)\{([^}]+)\}/g,(s,n)=>n.split(',').map(k=>ref(k,s.startsWith('\\eq'))).join(', '))
    .replace(/\\cite(?:\[([^\]]*)\])?\{([^}]+)\}/g,(_,note,n)=>'['+n.split(',').map(k=>{
      k=k.trim()
      if(!cites[k])throw Error('Missing citation '+k)
      return '\\href{/papers/shared-circuits/references/\\#ref-'+k+'}{'+cites[k]+'}'
    }).join(', ')+(note?', '+note:'')+']')
    .replace(/\\(?:code|path)\{([^{}]*)\}/g,(_,s)=>'\\texttt{'+s.replaceAll('\\_','_').replaceAll('_','\\_')+'}')
    .replace(/\\qedref\{/g,'\\par\\noindent\\textit{Lean.} {')
    .replace(/\\label\{([^}]+)\}/g,(_,k)=>stamp('<span class="anchor" id="'+k+'"></span>'))
  let html=pandoc(pre)
  html=html.replace(/<p>QGCTANCHOR(\d+)END<\/p>/g,(_,n)=>ids[n-1])
  if(html.includes('QGCTANCHOR')) throw Error('Lost anchor '+html.match(/.{0,60}QGCTANCHOR.{0,60}/)[0])
  const holder=document.createElement('article')
  holder.innerHTML=html
  for (const el of holder.querySelectorAll('span.math')) {
    const tex=el.textContent.trim()
    if(!/^\\[[(][\s\S]*\\[\])]$/.test(tex)) throw Error('Bad math '+tex.slice(0,100))
    const display=el.classList.contains('display')
    el.innerHTML=maths(tex.slice(2,-2),display)
  }
  for(const el of holder.querySelectorAll('h1,h2,h3,h4')) {
    if(el.nextElementSibling?.matches('.anchor')){
      const key=el.nextElementSibling.id
      el.nextElementSibling.remove()
      el.id=key
    }
    if(el.id && labels[el.id]) {
      const number = document.createElement('span')
      number.className='section-number'
      number.textContent=labels[el.id].no+' '
      el.prepend(number)
    }
  }
  for(const p of holder.querySelectorAll('p')){
    if(p.firstElementChild?.localName==='em' && p.firstElementChild.textContent==='Lean.') p.className='proofref'
  }
  if(holder.querySelectorAll('.statement').length!==theoremNo)throw Error('Lost theorem')
  if(holder.querySelectorAll('h1').length>1) throw Error('One primary heading expected')
  return holder
}

const abstract = main.split('\\begin{abstract}')[1].split('\\end{abstract}')[0]
export function chapters() {
  const all=[{title:'Abstract',href:'/papers/shared-circuits/',num:'',part:'abstract',src:abstract},...files]
  let count=0, stats={statements:0,proofs:0,equations:0,maths:0}
  for (const f of all) {
    const node=convert(f.src)
    const title=node.querySelector('h1')
    if(title) f.title=title.textContent.replace(/^\s*(?:\d+|A)\s+/,'').trim()
    f.heads=[...node.querySelectorAll('h2')].map((h,i)=>{
      if(!h.id)h.id='sub-'+i
      return {title:h.textContent,id:h.id}
    })
    stats.statements+=node.querySelectorAll('.statement').length
    stats.proofs+=node.querySelectorAll('.proof').length
    stats.equations+=node.querySelectorAll('.eqno').length
    stats.maths+=node.querySelectorAll('.katex').length
    f.html=node.innerHTML
    count+=f.html.length
  }
  console.log(files.length+' parts including references, '+(count/1000000).toFixed(1)+' MB',stats)
  if(mathErrors.size){
    console.error([...mathErrors.entries()].slice(0,14))
    throw Error('KaTeX errors in '+mathErrors.size+' forms')
  }
  return all
}
