// Stereographic projection of pairs of unit phases. Rotating in R^4
// before projecting gives a cyclide in R^3. Phase loops stay circles.
import sharp from 'sharp'

const tau = 2*Math.PI
const S = Math.sin, C = Math.cos, q = Math.SQRT1_2
function point(u,v) {
  const [x,y,z,w]=[C(u)*q,S(u)*q,C(v)*q,S(v)*q]
  const a=.23, b=-.48, c=-.64
  const sc=1/(1-(S(a)*x+C(a)*w))
  const i=(C(a)*x-S(a)*w)*sc,j=y*sc,k=z*sc
  const s=C(b)*j-S(b)*k
  return [C(c)*i-S(c)*s,S(c)*i+C(c)*s,S(b)*j+C(b)*k]
}
const vec=(u,v)=>Array.from({length:3},(_,i)=>u[i]-v[i])
const cross=([a,b,c],[u,v,w])=>[b*w-c*v,c*u-a*w,a*v-b*u]
const light=(u,v)=>{
  const p=point(u,v)
  const n=cross(vec(point(u+.001,v),p),vec(point(u,v+.001),p))
  return n[2]/Math.hypot(...n)
}
export async function draw() {
  const all=[], dots=[]
  let x0=Infinity,x1=-Infinity,y0=Infinity,y1=-Infinity
  for(const [count,steps,twist] of [[112,256,1],[76,288,-1]]){
    for(let j=0;j<count;j++){
      const t=j*tau/count
      let prev
      for(let k=0;k<=steps;k++){
        const u=k*tau/steps, v=t+twist*u
        const p=point(u,v)
        x0=Math.min(x0,p[0]); x1=Math.max(x1,p[0])
        y0=Math.min(y0,p[1]); y1=Math.max(y1,p[1])
        const h=Math.abs(light(u,v))
        if(prev) all.push({p,q:prev,accent:j%14===0,twist,h})
        if(k%32===0&&j%4===0) dots.push(p)
        prev=p
      }
    }
  }
  const scale=Math.min(620/(x1-x0),518/(y1-y0))
  function xy([x,y]) {
    return [(340+scale*(x-(x0+x1)/2)).toFixed(2),(294+scale*(y-(y0+y1)/2)).toFixed(2)]
  }
  const palette=[[71,118,192],[110,238,246],[184,255,215]]
  const mix=(p,q,t)=>p.map((c,k)=>Math.round(c+(q[k]-c)*t))
  const clip=n=>Math.max(0,Math.min(1,n))
  let strokes=''
  all.sort((a,b)=>a.p[2]-b.p[2])
  const near=all.at(-1).p[2],far=all[0].p[2]
  for(const {p,q:prev,twist,h,accent} of all){
    const [x,y]=xy(p),z=clip((p[2]-far)/(near-far))
    const t=clip(.51+.36*Math.sin((x-222)/127)+.09*twist+.25*(z-.45))
    const hue=t<.5?mix(palette[0],palette[1],2*t):mix(palette[1],palette[2],t*2-1)
    const color='rgb('+hue.join(',')+')'
    const opacity=(.22+.73*z*z)*(twist===1?.87:.57)*(.76+.67*(1-h))
    strokes+='<path d="M'+xy(prev).join(' ')+'L'+x+' '+y+'" stroke="'+color+'" stroke-opacity="'+clip(accent?opacity*1.68:opacity).toFixed(2)+'" stroke-width="'+(accent?1.45:twist===1?.82:.52)+'"/>'
  }
  const marks=dots.map(p=>{const [x,y]=xy(p);return '<circle cx="'+x+'" cy="'+y+'" r="1.25" fill="white" fill-opacity=".62"/>'}).join('')
  const svg='<svg xmlns="http://www.w3.org/2000/svg" width="1632" height="1416" viewBox="0 0 680 590"><g stroke-linecap="round" fill="none">'+strokes+'</g>'+marks+'</svg>'
  const layers=await sharp(Buffer.from(svg)).png().toBuffer()
  const glow=await sharp(layers).blur(13).modulate({brightness:1.5}).png().toBuffer()
  const art=await sharp(glow).composite([{input:layers}]).png().toBuffer()
  await sharp(art).resize(1320).webp({quality:88,alphaQuality:90,effort:5}).toFile('public/phases.webp')
  return art
}
