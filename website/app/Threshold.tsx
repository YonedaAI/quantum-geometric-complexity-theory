'use client'
import { useState } from 'react'

const steps = [
  { m:'0', text:<>The empty word is the only input tested. The first passing budget is positive and below 2<sup>33</sup>.</> },
  { m:'2', text:<>By length two, every budget below 2<sup>80</sup> fails. The first passing budget lies below 2<sup>161</sup>.</> },
  { m:'4', text:<>The first passing budget reaches at least 2<sup>161</sup>. One 396-bit machine description suffices for all the tests through length four.</> },
  { m:'5,862', text:<>Every budget below 2<sup>397</sup> fails by length 5,862. The four sampled columns form a triangular matrix with determinant one in every field.</> }
]

export default function Threshold() {
  const [step, setStep] = useState(3)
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
        <p className="rank">Rank ≥ {step+1}</p>
        <p>{steps[step].text}</p>
      </div>
    </div>
  </div>
}
