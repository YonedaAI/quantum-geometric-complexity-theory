'use client'
import { useState } from 'react'

const side = 16
const successes = [62.5, 75, 87.5, 100]
export default function Register() {
  const [success, choose] = useState(75)
  // A side has 16 cells. The four available biases are exact binary fractions.
  const width = side * (2 * success / 100 - 1)
  const strict = width < side
  const lower = width ** 2 + Number(strict)
  const bits = Math.ceil(Math.log2(lower))
  return <div className="experiment register">
    <div className="plothead">
      <p>Mean success</p>
      <div className="lengths" role="group" aria-label="Mean success probability">
        {successes.map(p=><button type="button" key={p} aria-pressed={p===success}
          onClick={()=>choose(p)}>{p}%</button>)}
      </div>
    </div>
    <div className="register-plot">
      <svg viewBox="0 0 256 256" role="img" aria-label={lower+' of 256 dimensions required by the lower bound'}>
        <defs>
          <pattern id="dimension" width="16" height="16" patternUnits="userSpaceOnUse">
            <rect x="1.5" y="1.5" width="13" height="13" rx="2.5" fill="currentColor"/>
          </pattern>
          <mask id="register-grid"><rect width="256" height="256" fill="url(#dimension)" color="white"/></mask>
        </defs>
        <g mask="url(#register-grid)">
          <rect width="256" height="256" fill="var(--border)"/>
          <rect data-side={width} y={256-width*16} width={width*16} height={width*16} fill="var(--accent)"/>
          {strict && <rect data-extra="1" x={width*16} y="240" width="16" height="16" fill="var(--gold)"/>}
        </g>
      </svg>
      <div aria-live="polite" aria-atomic="true">
        <p>Lower bound</p>
        <p className="register-number"><strong>{lower}</strong> / 256</p>
        <p>dimensions</p>
        <p className="register-note">{lower===256?'Eight qubits suffice and are necessary for perfect answers.':
          'A single register without a classical label needs at least '+bits+' qubits.'}</p>
      </div>
    </div>
    <p className="register-law">The green square shows the basic bound of 256 × (2<i>p</i> − 1)² for success rate <i>p</i>. {strict ? <>The <span>gold cell</span> marks the extra dimension required by the strict bound. The minimum could be higher.</> : <>At 100% this bound is exact.</>}</p>
  </div>
}
