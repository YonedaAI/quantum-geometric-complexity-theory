'use client'
import { useState } from 'react'

// encNat lists the low bits first. Appending the bits of 8 gives a
// seven-digit name for a three-bit payload. A unit costs 8b+11 bits.
export default function Labels(){
  const [label, setLabel] = useState(5)
  const [negative, setNegative] = useState(true)
  const id=8*2**3+label
  return <div className="experiment labels">
    <div className="plothead">
      <p>Three label bits</p>
      <div className="lengths" role="group" aria-label="Label in low bit first order">
        {[0,1,2].map(b=><button key={b} type="button" aria-label={'Toggle bit '+(b+1)}
          aria-pressed={Boolean(label&(1<<b))}
          onClick={()=>setLabel(v=>v^(1<<b))}>{(label>>b)&1}</button>)}
      </div>
    </div>
    <div aria-live="polite" aria-atomic="true">
      <div className="formula-demo">
        <div><span>x<sub>{id}</sub></span><small>67 bits</small></div>
        <em>∧</em>
        <div><span>x<sub>1</sub> ∧ {negative?'¬':''}x<sub>1</sub></span><small>38 bits</small></div>
      </div>
      <div className="outcome"><strong>{negative?'Contradiction':'Satisfiable'}</strong>
        <button onClick={()=>setNegative(v=>!v)} type="button">Flip the final sign</button></div>
      <p>{negative?'The last two clauses disagree about x₁.':'Setting both variables to true satisfies every clause.'} Changing the label only changes the first variable’s name.</p>
    </div>
    <p className="example-note">This 105-bit example illustrates the encoding. The lower bound applies at sufficiently large lengths.</p>
  </div>
}
