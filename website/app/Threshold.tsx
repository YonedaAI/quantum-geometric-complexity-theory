'use client'
import { useState } from 'react'

const steps = [
  { m:'0', text:<>The first program that gets the empty word right also handles both one-bit words. The column repeats at length one.</> },
  { m:'2', text:<>The first passing program uses 160 bits. Every program that short passing through length two also passes through length three.</> },
  { m:'4', text:<>The first passing list contains at least 2<sup>161</sup> programs. A 396-bit description suffices, so the list has fewer than 2<sup>397</sup> entries.</> },
  { m:'5', text:<>Lists below 2<sup>397</sup> fail. A 492-bit program passes all 63 tests. It accepts both <code>10100</code> and <code>101000</code>, missing the empty clause added by the final zero. That rules out one program at length six.</> },
  { m:'118', text:<>Every list of fewer than 2<sup>493</sup> programs fails by length 118. These five columns give a square with determinant one over every field. Other columns could raise the rank further.</> }
]

export default function Threshold({firstSizes}:{firstSizes:string[]}) {
  const [step, setStep] = useState(steps.length-1)
  return <div className="experiment">
    <div className="plothead">
      <p>Input length cutoff</p>
      <div className="lengths" role="group" aria-label="Choose a maximum input length">
        {steps.map(({m},i)=><button type="button" key={m} aria-pressed={step===i} onClick={()=>setStep(i)}>{m}</button>)}
      </div>
    </div>
    <div className="plot">
      <table aria-label="Comparison table. The highlighted square is the selected minor.">
        <thead><tr><th scope="col" aria-label="Budget by length"></th>{steps.map(({m},i)=><th scope="col" key={m} className={i<=step?'':'faint'}>{m}</th>)}</tr></thead>
        <tbody>{steps.map(({m},i)=><tr key={m}>
          <th scope="row" className={i<=step?'':'faint'}><i>b</i><sub>{m}</sub></th>
          {steps.map((s,j)=><td key={s.m} className={(i===j?'diag':i>j?'one':'zero')+((i>step||j>step)?' faint':'')}>{Number(i>=j)}</td>)}
        </tr>)}</tbody>
      </table>
      <div className="plottext" aria-live="polite">
        <p className="rank">Rank {step===steps.length-1?'≥':'='} {step+1}</p>
        <p>{steps[step].text}</p>
        {firstSizes[step] && <p className="exact-size">First passing list size
          <strong>{firstSizes[step]}</strong></p>}
      </div>
    </div>
  </div>
}
