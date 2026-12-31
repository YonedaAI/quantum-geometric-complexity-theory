import { rmSync, readFileSync, writeFileSync, cpSync, copyFileSync, mkdirSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { chapters } from './article.mjs'
import { draw } from './phases.mjs'
import sharp from 'sharp'

const read = f => readFileSync(f,'utf8')
const write = (path,body)=>writeFileSync('public/'+path,body)
const mkdir = dir => mkdirSync(dir,{recursive:true})
const html=s=>s.replaceAll('&','&amp;').replaceAll('"','&quot;').replaceAll('<','&lt;').replaceAll('>','&gt;')
const url=process.env.VERCEL_PROJECT_PRODUCTION_URL ? 'https://'+process.env.VERCEL_PROJECT_PRODUCTION_URL :
  process.env.NEXT_PUBLIC_SITE_URL || 'http://127.0.0.1:8776'
const base=new URL(url)
if(base.pathname!=='/' || (!['127.0.0.1','localhost'].includes(base.hostname) && base.protocol!=='https:'))
  throw Error('Use an HTTPS origin in NEXT_PUBLIC_SITE_URL')
const pdf='quantum-geometric-complexity.pdf'
const bundle='yoneda-lean.zip'
const pdfInfo=execFileSync('pdfinfo',['../paper/main.pdf'],{encoding:'utf8'})
const get=k=>pdfInfo.match(new RegExp('^'+k+':\\s+(.+)$','m'))[1].trim()
const title=get('Title'), author=get('Author'), pages=Number(get('Pages'))
const theme=JSON.parse(read('theme.json'))
const revision=process.env.YONEDA_SOURCE_REVISION||execFileSync('git',['rev-parse','HEAD'],{encoding:'utf8'}).trim()
const git=(...cmd)=>execFileSync('git',['-C','..',...cmd],{encoding:'utf8'})
if(!/^[0-9a-f]{40}$/.test(revision))throw Error('Source revision missing')
const publishedPaths=["lean","verification","Makefile","jobs.py","jobs.html","research/observations.py","research/observations.json","research/screen.py","README.md","paper","website",".gitignore"]
git('diff','--quiet',revision,'HEAD','--',...publishedPaths)
const files=chapters()
const first=files[0], index=first.href
first.page=1
const textPages=execFileSync('pdftotext',['-layout','../paper/main.pdf','-'],{encoding:'utf8',maxBuffer:8*1024*1024}).split('\f')
const referencePage=textPages.findIndex(p=>/^\s*References\s*$/m.test(p))+1
if(referencePage<=1)throw Error('No bibliography in the paper PDF')
files.at(-1).page=referencePage
const paper={title,author,pages,url:base.origin,revision,repository:'https://github.com/YonedaAI/quantum-geometric-complexity-theory',
  alphaxiv:'https://www.alphaxiv.org/abs/2612.quantum-geometric-complexity-shared-circuits',href:index,source:'/'+bundle,pdf:'/'+pdf,
  refs:files.at(-1).html.match(/class="reference"/g)?.length,
  abstract:'A lower bound for shared Boolean circuits forces exponentially many errors on a fixed binary SAT encoding. An independent rank criterion characterizes P ≠ NP.',
  slug:'shared-circuits',category:'cs.CC',hasCode:true}
mkdir('generated')
mkdir('public/lean')
mkdir('public/fonts')
copyFileSync('../paper/main.pdf','public/'+pdf)
paper.pdfSha256=createHash('sha256').update(readFileSync('public/'+pdf)).digest('hex')
git('archive','--format=zip','--prefix=yoneda-qgct/','--output=website/public/'+bundle,revision,
 ...publishedPaths)
paper.zipSha256=createHash('sha256').update(readFileSync('public/'+bundle)).digest('hex')
const archive= name => git('show',revision+':'+name)
const source=archive('lean/QGCT/Certified.lean')
const decls=[...source.matchAll(/^theorem (\w+)\b[^]*?(?=^theorem |^end YonedaAI)/gm)].map(m=>m[1])
const targets=JSON.parse(archive('verification/challenges/transfer.json')).theorem_names
for(const t of targets)if(!decls.includes(t.split('.').at(-1)))throw Error('Missing source '+t)
paper.statements=targets.length
const volume=JSON.parse(archive('verification/challenges/volume.json')).theorem_names
const sat=archive('verification/SatVolume.lean')
for(const t of volume)if(!sat.includes('\ntheorem '+t.split('.').at(-1)+' :'))throw Error('Missing source '+t)
paper.volumeStatements=volume.length
// Expose receipts from the exact git revision in the download. Partial
// editions can carry a subset. Never reuse build output from another run.
const proofFiles=git('ls-tree','-r','--name-only',revision,'verification').trim().split('\n')
mkdir('public/verification')
const digest=str=>createHash('sha256').update(str).digest('hex')
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
const success=(obj,keys)=>eq(Object.keys(obj).sort(),[...keys].sort())&&keys.every(k=>obj[k]==='success')
const baseStages=['resolve_dependencies','check_axioms']
const proofStages=[...baseStages,'build_challenge','export_challenge','build_solution','export_solution']
const checkers=['Lean default','Lean paranoid','con-leche','con-ron']
const axioms=['Classical.choice','Quot.sound','propext']
const bounds=[]
paper.receipts=[]
for(const [name,label,kind,list,cmd] of [
  ['receipt','Library replay',null,null,'make verify'],
  ['transfer-receipt','Transfer statements','Transfer',targets,'make compare-verify'],
  ['volume-receipt','SAT bounds','Volume',volume,'make matrix-verify']
]){
  const path='verification/'+name+'.json'
  if(!proofFiles.includes(path)){
    rmSync('public/'+path,{force:true})
    continue
  }
  const raw=archive(path)
  const report=JSON.parse(raw)
  if(report.sandboxed!==true||report.judgement!=='accepted'||!/^[a-f0-9]{64}$/.test(report.source_sha256)
    ||report.toolchain!==archive('lean/lean-toolchain').trim()
    ||!success(report.kernels,checkers)
    ||!success(report.stages,kind?proofStages:[...baseStages,'build_report'])
    ||!eq(report.permitted_axioms??report.axioms,axioms))
    throw Error('Incomplete verification receipt at '+path)
  if(kind){
    const root='verification/challenges/'
    if(!success(report.comparisons,['comparator','con-leche'])||!eq(report.theorems,list)||
        report.challenge_sha256!==digest(archive(root+kind+'.lean'))||
        report.config_sha256!==digest(archive(root+kind.toLowerCase()+'.json')))
      throw Error('Receipt and specification differ at '+path)
  }
  if(kind!=='Volume')bounds.push(report)
  write(path,raw)
  paper.receipts.push({href:'/'+path,sha256:digest(raw),label,cmd,
    count:list?list.length:report.modules_excluding_root+1,source:report.source_sha256})
}
if(bounds.length){
  const results=JSON.parse(execFileSync('python3',['-B','-c',[
    'from verification import replay',
    'import json',
    'print(json.dumps(replay.source(replay.LEAN)))'
  ].join('\n')],{cwd:'..',encoding:'utf8'}))
  git('diff','--quiet',revision,'--','lean')
  if(bounds.some(r=>r.source_sha256!==results.source_sha256
      ||r.modules_excluding_root!==results.modules_excluding_root))
    throw Error('The release receipts must match the Lean sources')
}
const resources={
 'Table':'Prefix/Table','Horizon':'Fourth/Horizon','Minor':'First/Minor','Networks':'Prefix/Networks',
 'Window':'Triples/Window','Approximate':'Joint/Approximate','Model':'WalshComplex/Model',
 'Certified':'Certified','Duplicate':'Consistency/Duplicate','TideRatio':'Quantum/TideRatio',
 'SatVolume':'@verification/SatVolume', 'BandSync':'Consistency/BandSync',
 'Quantitative':'WalshGap/Quantitative', 'SatRouteNetwork':'Quantum/SatRouteNetwork',
 'SatEntropySharp':'Quantum/SatEntropySharp', 'SatDensityTop':'Quantum/SatDensityTop',
 'Queries':'Sight/Queries','Public':'Sight/Public',
 'Rates':'NameGrowth/Rates','Raw':'NameGrowth/Raw','Typical':'NameGrowth/Typical',
 'Price':'NameGrowth/Price','Memory':'NameGrowth/Memory','States':'NameGrowth/States',
 'LengthTails':'NameGrowth/Tails','ParityQueries':'NameGrowth/Queries'
}
for (const [name,file] of Object.entries(resources)){
 const path=(file.startsWith('@')?file.slice(1):'lean/QGCT/'+file)+'.lean'
 const body=archive(path)
 write('lean/'+name+'.lean',body)
 write('lean/'+name+'.html','<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>'+name+'.lean · YonedaAI</title><link rel="stylesheet" href="/type.css"><link rel="stylesheet" href="/reader.css"><body><header><a href="/" class="brand"><img src="/mark.svg" alt="">YonedaAI</a><a href="/'+bundle+'" download>Lean repository ↓</a></header><main class="lean"><a href="/#results">← Results</a><h1>'+name+'.lean</h1><p>'+path+' · <a href="'+paper.repository+'/blob/'+revision+'/'+path+'">'+revision.slice(0,8)+' on GitHub</a> · <a href="'+name+'.lean" download>Download file</a></p><pre><code>'+body.split('\n').map((line,j)=>'<span id="L'+(j+1)+'"><a aria-label="Line '+(j+1)+'" href="#L'+(j+1)+'">'+(j+1)+'</a>'+html(line)+'</span>').join('\n')+'</code></pre></main></body></html>')
}
writeFileSync('generated/paper.json',JSON.stringify(paper,null,2))
write('papers.json',JSON.stringify([paper],null,2))
for(const font of ['newsreader','dm-sans']){
  for(const variant of ['normal','italic']){
    const name = font+'-latin-wght-'+variant+'.woff2'
    copyFileSync('node_modules/@fontsource-variable/'+font+'/files/'+name,'public/fonts/'+name)
  }
  copyFileSync('node_modules/@fontsource-variable/'+font+'/LICENSE','public/fonts/'+font+'-license.txt')
}
const fonts=['newsreader','dm-sans'].flatMap((f,i)=>['normal','italic'].map(st=>'@font-face{font-family:'+(i?'DM':'NR')+';src:url(/fonts/'+f+'-latin-wght-'+st+'.woff2) format("woff2");font-display:swap;font-weight:200 900;font-style:'+st+'}')).join('\n')
write('type.css', fonts+'\n:root{'+Object.entries(theme.colors).map(([name,hex])=>'--'+name.replace(/[A-Z]/g,x=>'-'+x.toLowerCase())+':'+hex+';').join('')+'}')
cpSync('node_modules/katex/dist/fonts','public/fonts',{recursive:true})
copyFileSync('node_modules/katex/dist/katex.min.css','public/katex.css')
copyFileSync('node_modules/katex/LICENSE','public/fonts/katex-license.txt')
copyFileSync('reader.css','public/reader.css')
write('mark.svg','<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 40 40" fill="none" stroke="#92f5d9" stroke-width="1.8"><path d="M20 2 37 12 20 22 3 12Z M3 19.5 20 29.5 37 19.5 M3 27 20 37 37 27 M20 22V37"/><path d="M3 12V27M37 12V27" stroke-opacity=".42"/></svg>')
const matching = ['o','a₁','a₂','a₃','i']
write('matching.svg','<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 500 208"><defs><marker id="a" markerWidth="6" markerHeight="6" refX="5" refY="3" orient="auto"><path fill="#96eadc" d="M0 0L6 3L0 6Z"/></marker></defs><g fill="#f2f5ee" font-family="serif" font-size="22"><text x="0" y="32">Source</text><text x="0" y="156">Reference</text><text x="0" y="199">Size</text>'+
matching.map((s,i)=>{const x=126+85*i; return '<g text-anchor="middle"><text x="'+x+'" y="32">'+s+'</text><text x="'+x+'" y="156">'+s+'</text><text x="'+x+'" y="199">'+[0,1,2,3,1][i]+'</text></g><line marker-end="url(#a)" x1="'+x+'" y1="41" x2="'+(126+85*[3,0,1,2,4][i])+'" y2="129" stroke="#96eadc" stroke-width="2"/>'}).join('')+'</g></svg>')

const phase = await draw()
const graphic=await sharp(phase).resize(630).png().toBuffer()
const cover='<svg width="1200" height="630" xmlns="http://www.w3.org/2000/svg"><rect width="1200" height="630" fill="#071319"/><g fill="#f3f3ee"><text x="74" y="93" font-family="sans-serif" font-size="36" font-weight="bold">YonedaAI</text><text x="70" y="286" font-family="serif" font-size="84">Partial results</text><text x="70" y="384" font-family="serif" font-size="84">toward P ≠ NP</text><text x="74" y="538" font-family="sans-serif" fill="#92f5d9" font-size="26">Quantum Geometric Complexity Theory</text></g></svg>'
await sharp(Buffer.from(cover)).composite([{input:graphic,left:553,top:40}]).png({palette:true,quality:97}).toFile('public/cover.png')
write('sections.json',JSON.stringify(files.map(({title,num,page,href})=>({title,num,page,href}))))
for(const [i,f] of files.entries()) {
  const sectionName=f.num?f.num+' · '+f.title:f.title
  const navigation=files.map(g=>'<a '+(f===g?'aria-current="page" ':'')+'href="'+g.href+'"><span>'+(g.num||'·')+'</span>'+html(g.title)+'</a>').join('')
  const sub=f.heads.map(s=>'<a href="#'+html(s.id)+'">'+html(s.title)+'</a>').join('')
  const pageTitle=i===0?title:sectionName+' · '+title
  const link=(d,caption)=>files[i+d]?'<a href="'+files[i+d].href+'"><small>'+caption+'</small>'+html(files[i+d].title)+'</a>':'<span></span>'
  const tool='<nav aria-label="Paper contents" class="chapters">'+navigation+'</nav>'
  const intro='<h1>'+html(title)+'</h1><div class="byline">'+html(author)+' · December 2026 · '+pages+' pages · <a href="'+paper.alphaxiv+'">alphaXiv</a></div><section class="guide" aria-label="Reading guide"><h2>What this proves about P versus NP</h2><p>The comparison table asks whether one program on a finite list gets every SAT answer right up to a chosen input length. Its rank grows without bound exactly when P ≠ NP.</p><p>We prove that the rank eventually reaches at least <strong>four</strong>. It could still stop at a finite value. A separation proof must show that every fixed list eventually fails.</p><p>Our circuit bound rules out a range of small circuits. A polynomial-time program can use larger ones. The quantum bound measures the extra memory needed to answer a question chosen after storage.</p><div><a href="/#table">Try the table</a><a href="/papers/shared-circuits/conclusion/">Read the conclusion</a><a href="'+paper.repository+'">GitHub</a></div></section><h2 id="abstract">Abstract</h2>'
  const head='<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+html(pageTitle)+'</title><meta name="description" content="'+html(paper.abstract)+'"><meta name="author" content="'+html(author)+'"><link rel="icon" href="/mark.svg"><link rel="canonical" href="'+base.origin+f.href+'"><meta property="og:title" content="'+html(pageTitle)+'"><meta property="og:type" content="article"><meta property="og:url" content="'+base.origin+f.href+'"><meta property="og:description" content="'+html(paper.abstract)+'"><meta property="og:image" content="'+base.origin+'/cover.png"><meta name="twitter:card" content="summary_large_image"><meta name="twitter:image" content="'+base.origin+'/cover.png"><link rel="stylesheet" href="/type.css"><link rel="stylesheet" href="/katex.css"><link rel="stylesheet" href="/reader.css"></head>'
  const top='<body><a class="skip" href="#text">Skip to text</a><header><a class="brand" href="/"><img alt="" src="/mark.svg">YonedaAI</a><div><a href="/#results" class="back">Results</a><a href="/'+bundle+'" class="back" download>Lean source</a><a href="/'+pdf+(f.page?'#page='+f.page:'')+'" class="pdf">Open PDF ↗</a></div></header>'
  const side='<div class="reading"><aside><a class="book" href="'+index+'">'+html(title)+'</a><details id="chapters"><summary>All sections</summary>'+tool+'</details>'+(sub?'<nav aria-label="In this section" class="sub">'+sub+'</nav>':'')+'</aside>'
  const body='<main id="text">'+(i?'<a class="return" href="'+index+'">← Paper overview</a>':'')+'<article>'+(i===0?intro:'')+f.html+'</article><nav class="pager" aria-label="Previous and next">'+link(-1,'← Previous')+link(1,'Next →')+'</nav>'+(i===0?'<h2>Contents</h2><div class="index">'+tool+'</div>':'')+'<footer>'+html(author)+' <a href="#text">Back to top ↑</a></footer></main></div>'
  const js='<script src="/reader.js"></script></body></html>'
  mkdir('public'+f.href)
  write(f.href.slice(1)+'index.html',head+top+side+body+js)
}
write('reader.js',`
const menu = document.querySelector('#chapters')
const links = [...document.querySelectorAll('.sub a')]
const heads = links.map(a=>document.getElementById(decodeURIComponent(a.hash.slice(1))))
function scrollChapter(){
  let current=-1
  for (let k=0;k<heads.length;k++) if (heads[k]?.getBoundingClientRect().top<145) current=k
  links.forEach((a,k)=>a.classList.toggle('active',k===current))
}
addEventListener('scroll',scrollChapter,{passive:true})
scrollChapter()
menu.addEventListener('toggle',()=>{
  if(menu.open) {
    const link=menu.querySelector('[aria-current]')
    if (link) menu.querySelector('nav').scrollTop=link.offsetTop-88
  }
})
addEventListener('keydown',e=>{if(e.key==='Escape'){menu.open=false;menu.querySelector('summary').focus()}})
document.addEventListener('click',event=>{if(!menu.contains(event.target))menu.open=false})
`)
console.log('Prepared',paper.title,'at',paper.revision.slice(0,8))
