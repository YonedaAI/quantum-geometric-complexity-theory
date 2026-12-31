import paper from '../generated/paper.json'
import Labels from './Labels'
import Threshold from './Threshold'
import Register from './Register'

const path = paper.href
function Arrow({down=false,out=false}:{down?:boolean,out?:boolean}){
  return <svg aria-hidden="true" width="18" height="18" viewBox="0 0 20 20" fill="none" stroke="currentColor" strokeWidth="1.6" strokeLinecap="round" strokeLinejoin="round">
    <path d={down?'M10 2v11m-4-4 4 4 4-4M3 13v4h14v-4':out?'M4 16 16 4M5 4h11v11':'M3 10h14m-6-6 6 6-6 6'}/>
  </svg>
}
const items=[
  {title:'An error rate fixed by the encoding', subject:'SAT circuits', file:'SatVolume',section:'volume/#cor:error-rate',
    description:<>Take any family of linear-size circuits with fan-in at most two. Let <i>D</i><sub>L</sub> count the distinct sets of variables in unit formulas it gets wrong. Then log₂ <i>D</i><sub>L</sub> / <i>L</i> tends to ⅛. Counting all sets the decoder can produce gives the same exponent. This measures how many different sets occur among the errors, without estimating the fraction of all words misclassified.</>},
  {title:'How widespread are the mistakes?', subject:'Variable sets', file:'SatDensityTop',section:'volume/#th:unit-density',
    description:<>At length <i>L</i> ≥ 431, any circuit with at most <i>L</i> − 426 gates of fan-in at most two has errors covering at least a fraction 1 / [2<sup>118</sup>(<i>L</i> + 19)³(<i>L</i> + 1)⁴] of the variable sets that can occur on unit formulas. We can choose those errors so that no set contains another.</>},
  {title:'What changes when a frame ends early?', subject:'Binary encoding', file:'Rates',section:'growth/#th:growth',
    description:<>Both families of variable sets have leading rate <i>L</i>/8 in their base-two logarithms. The coefficient of √<i>L</i> is about 0.448 for exact unit formulas and 0.691 for arbitrary decoder inputs. The difference comes from how many framing bits a name needs.</>},
  {title:'Which variable names occur among mistakes?', subject:'Length distribution', file:'Typical',section:'profile/#th:concentration',
    description:<>Under the <i>L</i> − 426 gate bound, pick an error support uniformly. The number of names longer than any fixed multiple of √<i>L</i> concentrates around a predicted curve. The same curve describes any largest collection of mutually incomparable error supports.</>},
  {title:'How long can a limited program keep passing?',subject:'Program length',file:'Linear',section:'fifth/#th:key-length',
    description:<>Let <i>L</i> be the bit length of a program in the chosen order. If it lacks a work tape, a nonblank work write or either direction of work-head motion, it makes a SAT error by length ⌊<i>L</i>/2⌋ + 50. Instructions the program actually selects have distinct keys. Counting the bits in those keys gives a bound for every description length.</>},
  {title:'One bit or one qubit?',subject:'Quantum readout',file:'Readout',section:'profile/#prop:two-bit',anchor:'#L864',
    description:<>Send a message about two random bits. The reader then gets one of four equally likely questions about the first bit, the second, their parity or the empty set. A classical bit answers correctly at most 13/16 of the time (81.25%). A qubit reaches (5 + √3)/8 (about 84.15%) and cannot do better. Four states at the vertices of a regular tetrahedron attain the optimum. This comparison concerns the four questions in this experiment.</>},
  {title:'What does a classical label save?', subject:'Quantum readout', file:'Price',section:'profile/#th:thermal',
    description:<>A classical label can select a smaller quantum register. Count the dimensions across every label and a fixed positive bias for random parity still requires a dimension proportional to the number of supports. This persists when we keep only supports passing finitely many length tests.</>},
  {title:'A square-root correction', subject:'Unread inputs', file:'SatEntropySharp',section:'volume/#th:unread-sign',
    description:<>With at most <i>cL</i> gates for a fixed <i>c</i> &lt; 1, the logarithm of the count is <i>L</i>/8 + Θ(√<i>L</i>). One interior input bit cannot affect the output. We place the sign of a literal there and vary the names on both sides.</>},
  {title:'Two lists inside a formula', subject:'Tensor networks', file:'SatRouteNetwork',section:'volume/#lem:restrict-tagged',
    description:<>Positive clauses encode one list of records, negative clauses the other. The formula is satisfiable exactly when the lists are disjoint. Fixing or summing selected input bits turns a network for this test into one for matching tagged records, keeping every internal edge.</>},
  {title:'The same error in disjoint alphabets', subject:'Clause deletion', file:'BandSync',section:'deletion/#th:bands',
    description:<>P ≠ NP is equivalent to every polynomial-time rule producing, at arbitrarily large lengths, more than any prescribed polynomial number of synchronized failures on separate sets of variables. Each group has a common answer pattern and either fails at leaves or at the same two adjacent deletions.</>},
  {title:'How far the complex advantage extends', subject:'Quantum geometry', file:'Quantitative',section:'frames/#th:walsh-penalty',
    description:<>For a Walsh matrix of order <i>N</i> = 2<sup><i>d</i></sup> with odd <i>d</i> ≥ 3, take rank <i>k</i> equal to 1 or <i>N</i> − 1. Complex factors achieve strictly smaller error than real factors throughout 0 &lt; <i>B</i>² &lt; <i>k</i>²/<i>N</i> + <i>N</i><sup>−3</sup>, where <i>B</i> is the factorization budget.</>},
  {title:'An exact test for separation', subject:'Uniform complexity', file:'Table',section:'accuracy/#th:grid',
    description:<>For each field, the comparison table’s rank tends to infinity exactly when P ≠ NP. If the rank stays bounded, a single polynomially clocked program is correct on every input.</>},
  {title:'One error forces many local failures', subject:'SAT encodings',file:'Duplicate',section:'deletion/#sec:bursts',
    description:<>Fix the number of clauses. If a proposed decision rule errs on an encoding with a literal, two lengths <i>p</i> + 4<i>d</i> and <i>q</i> + 4<i>d</i> together contain at least 2<sup><i>d</i></sup> distinct failing words for every <i>d</i> ≥ 0. Different words can encode the same formula.</>},
  {title:'Three positions suffice', subject:'Symmetry',file:'Window',section:'triples/',
    description:<>Consider swapping a 1 on the left with a 0 on the right among positions 8, 16 and 24. Separation is equivalent to every polynomial-time bit classifier giving the same label to some unsatisfiable word and its satisfiable partner under one such swap.</>},
  {title:'A sharp threshold for noisy readings', subject:'Tensor networks',file:'Networks',section:'accuracy/',
    description:<>At positive distance between two terminals, the minimum real network price for these tables tends to infinity exactly when P ≠ NP and the fixed nonnegative entrywise error is below ½. At ½ the constant matrix already suffices.</>},
  {title:'What a boundary must preserve', subject:'Reconstruction',file:'Approximate',section:'holography/',
    description:<>For <i>r</i> distinct witness patterns, reconstructing the associated sign products at normalized mean square error <i>η</i> ≥ 0 requires exactly max(1, ⌈(1 − <i>η</i>)<i>r</i>⌉) boundary dimensions. The loss averages over patterns and sign products.</>},
  {title:'Complex phases close two gaps', subject:'Quantum geometry',file:'Model',section:'frames/#sec:complex-walsh',
    description:<>In the Walsh approximation problem, complex phases attain the joint rank and norm bound for every admissible positive rank. When the bit count is odd and the norm constraint binds at positive price, real factors miss the bound at rank one and corank one.</>},
  {title:'Gate counts with shared wires', subject:'Boolean circuits',file:'Certified',section:'boolean/',
    description:<>For a word of <i>n</i> bits in the paper’s binary SAT encoding, a circuit needs at least 2<i>n</i> + ⌊<i>n</i>/37⌋ − 72 gates. This linear estimate allows reuse of wires and charges one gate for each binary AND, binary OR, NOT and constant.</>}
]
const related=[
  {title:'Mutually unbiased balanced functions and generalized random access codes',by:'Vaisakh M et al.',href:'https://arxiv.org/abs/2105.03932',note:'Theorem 2 treats the three nonconstant parities of two bits. Our experiment includes the empty query, checks both exact optima in Lean and bounds how close a near-optimal strategy must be to equality.'},
  {title:'Asymptotic spectral geometry and the complexity of tensors',by:'Huanyi Zhou',href:'https://arxiv.org/pdf/2611.38525v3#page=145',note:'Theorem 7.22 gives a lower bound for unit clauses with fixed-width names. We adapt the signed selector to a binary encoding in which names have variable length.'},
  {title:'Tagged permutations and bit tensor networks',by:'CSLib Frontier',href:'https://github.com/cslib-community/cslib-frontier/tree/a707f42e512d94c132c09c5cf1ee4c08bc44863f/comparisons/MatrixExponent',note:'This Lean comparison connects OpenAI’s tagged-permutation volume theorem to the circuit compiler. Our verification code assembles the pinned proof sources separately.'},
  {title:'Circuit lower bounds for Hamiltonian cycle and the permanent',by:'OpenAI',href:'https://github.com/openai/math/blob/main/lean/docs/379.md', note:'Euclidean prices for tensor networks give lower bounds for arithmetic circuits. Passing from coefficients to a Boolean decision changes the information a circuit must recover.'},
  {title:'VP ≠ VNP over every field',by:'Claude · Anthropic',href:'https://github.com/anthropics/formal-math/tree/main/vp-vnp', note:'The arithmetic separation has an explicit Lean statement. Its use of tensor cuts motivates the question of how one price can account for a wire used in many places.'},
  {title:'A circuit lower bound for binary-encoded 3-SAT',by:'Yianni & Allahyar',href:'https://arxiv.org/abs/2611.30887',note:'Tests inside variable identifiers yield a linear lower bound with leading coefficient 17/7. The encoding, gate basis and sequence of lengths differ from the ones here.'},
  {title:'Langlands reciprocity for GLₙ',by:'constantterm',href:'https://github.com/constantterm/gln',note:'Tensor induction and comparisons of Frobenius traces suggest finite tests of multiplicity. Our proofs calculate these finite quantities directly.'},
  {title:'Hardness of approximation',by:'Nagda, Raghavan & Thakurta',href:'https://arxiv.org/abs/2509.18057',note:'AlphaEvolve found finite constructions for graph cuts and traveling-salesman reductions. The authors then proved how each construction transfers a hardness bound.'}
]
export default function Home() {
  return <>
    <a className="skip" href="#main">Skip to research</a>
    <header className="wrap">
      <a href="/" className="brand"><img width="33" height="33" alt="" src="/mark.svg"/>YonedaAI</a>
      <nav aria-label="Primary">
        <a href="#results">Results</a>
        <a href="#paper">Paper</a>
        <a href="#related">Related work</a>
        <a className="repo" href={paper.repository}><svg width="17" height="17" viewBox="0 0 20 20" aria-hidden="true" stroke="currentColor" strokeWidth="1.6" strokeLinecap="round" strokeLinejoin="round" fill="none"><path d="M6 5 1 10l5 5m8-10 5 5-5 5m-2-13-4 16"/></svg>GitHub<Arrow out/></a>
      </nav>
    </header>
    <main id="main">
      <div className="wrap hero">
        <div className="hero-copy">
          <p className="discipline">Quantum Geometric Complexity Theory</p>
          <h1>Partial results<br/>toward P ≠ NP</h1>
          <p className="intro">How small can a SAT circuit be? We prove that circuits below a superlinear size bound make exponentially many mistakes, even on formulas with one literal per clause.</p>
          <div className="actions"><a className="primary" href={path}>Read the paper <Arrow/></a>
          <a className="download" href={paper.pdf} download><Arrow down/>Download PDF</a>
          <a className="download" href={paper.source} download><Arrow down/>Lean ZIP</a></div>
          <p className="byline">{paper.author} <span aria-hidden="true">·</span> {paper.date}</p>
        </div>
        <figure className="hero-figure">
          <img width="1320" height="1145" fetchPriority="high" src="/phases.webp"
            alt="Two families of curves cross on a projected Clifford torus. Its coordinates are complex numbers of equal modulus."/>
          <figcaption><a href={path+'frames/#sec:complex-walsh'}>Two complex phases on a Clifford torus <Arrow out/></a></figcaption>
        </figure>
      </div>
      <section className="wrap demonstration" id="results">
        <div className="explain">
          <h2>Different formulas <br/>at one length</h2>
          <p>For some <i>a</i>, <i>c</i> &gt; 0 and all sufficiently large bit lengths <i>L</i>, a circuit with at most <i>cL</i>(log₂ <i>L</i>)<sup><i>a</i></sup> gates makes at least <strong>2<sup>⌊<i>L</i>/9⌋</sup></strong> mistakes on unit clauses. Each gate can use up to two inputs. Wires can be reused freely.</p>
          <p>Give each group of formulas a different label. Encode it as a variable name so long that it cannot occur again. The new clause leaves satisfiability unchanged. Every group still contains a mistake.</p>
          <p>Toggle a label bit, then flip the final sign to see the difference.</p>
          <a className="line-link" href={path+'volume/#th:unit-antichain'}>Read the proof <Arrow/></a>
        </div>
        <Labels/>
      </section>
      <section className="wrap demonstration" id="table">
        <div className="explain">
          <h2>Five thresholds <br/>in the SAT table</h2>
          <p>List all polynomially clocked programs in a fixed order. For each length <i>m</i>, let <i>b</i><sub>m</sub> be the smallest list size that includes one program correct on every word through that length.</p>
          <p>Each column records a length. Each row gives a list size. A <strong>1</strong> means that some program on the list passes every test in that column.</p>
          <p>With enough rows, the rank is <strong>exactly four through length five</strong> and <strong>at least five through length 118</strong>. Select a length to see why. Separation requires ranks above every fixed bound.</p>
          <div className="links"><a className="line-link" href={path+'fifth/#th:fifth'}>Paper proof <Arrow/></a>
            <a className="line-link" href="/lean/Results.html#L18">Lean statements <Arrow/></a>
            <a className="line-link" href="/lean/Five.html#L35">Passing program <Arrow/></a>
            <a className="line-link" href={path+'fifth/#sec:block-example'}>Where it fails <Arrow/></a></div>
        </div>
        <Threshold firstSizes={paper.firstSizes}/>
      </section>
      <section className="wrap demonstration" id="register">
        <div className="explain">
          <h2>How much must a message remember?</h2>
          <p>Choose one of 256 distinct sets of variable names and send a message about it. Only then does the reader learn which names to count. Is that count odd or even?</p>
          <p>Choose the set and the question independently and uniformly. The message can carry a classical label and a quantum state. Each lit square represents one dimension across all the labels.</p>
          <p>One possible question asks about <strong>no names at all</strong>. The answer is always even. Accounting for that certainty raises the bound at every imperfect setting shown here.</p>
          <div className="links"><a className="line-link" href={path+'profile/#th:strict-readout'}>Paper proof <Arrow/></a>
            <a className="line-link" href="/lean/Readout.html#L321">Lean proof <Arrow/></a></div>
        </div>
        <Register/>
      </section>
      <section className="wrap findings">
        <div className="summary"><h2>Main results</h2>
          <p>The circuit bound applies even to a class of formulas that can be checked in polynomial time. To establish P ≠ NP through the rank criterion, the comparison table must reach arbitrarily high rank.</p></div>
        <div className="claims">
        {items.map((item,i)=><details key={item.title} open={i===0}>
          <summary><span className="topic">{item.subject}</span><span>{item.title}</span><span className="sign" aria-hidden="true"/></summary>
          <div><p>{item.description}</p>
            <a href={path+item.section}>{item.anchor?'Background in the paper':'Paper section'} <Arrow/></a>
            <a href={'/lean/'+item.file+'.html'+(item.anchor||'')}>Lean proof <Arrow/></a>
          </div>
        </details>)}
        </div>
      </section>
      <section id="paper" className="publication">
        <div className="wrap publication-row">
          <a className="cover" href={path} aria-label={'Read '+paper.title}>
            <div className="imprint"><img alt="" src="/mark.svg" width="22" height="22"/>YonedaAI</div>
            <span>{paper.title}</span><img alt="" className="cover-art" loading="lazy" src="/phases.webp" width="1320" height="1145"/>
          </a>
          <div className="book">
            <p className="discipline">Research paper</p>
            <h2>{paper.title}</h2>
            <p>{paper.author} <span>·</span> {paper.pages} pages <span>·</span> {paper.refs} references</p>
            <p>The paper connects a quantum return probability, a comparison of Frobenius operators and the price of a tensor network. Each measures the same decision on a finite table.</p>
            <div className="actions"><a className="primary" href={path}>Read online <Arrow/></a>
            <a className="download" href={paper.pdf} download><Arrow down/>PDF</a>
            <a className="download" href={paper.source} download><Arrow down/>Lean 4 source</a></div>
            <p className="more"><a href={paper.alphaxiv}>alphaXiv</a><span>·</span><a href={paper.repository}>GitHub repository</a><span>·</span><a href={path+'verification/'}>Reproduce the proofs</a><span>·</span><a href="/lean/Certified.html">{paper.statements} transfer statements</a><span>·</span><a href="/lean/SatVolume.html">{paper.volumeStatements} SAT bounds</a><span>·</span><a href="/lean/Results.html">{paper.extensionStatements} revised statements</a></p>
            {paper.receipts.length>0&&<details className="receipts" id="verification">
              <summary>Verification records<span aria-hidden="true">+</span></summary>
              <p>Each file records the checked source digest and the decisions of four Lean kernel checkers. The SAT bounds include the <a href={path+'verification/'}>compatibility edits</a> to the external proof. To repeat a check, run the command from the extracted archive.</p>
              <ul>{paper.receipts.map(r=><li key={r.href}>
                <a href={r.href}>{r.label} ({r.count.toLocaleString('en-US')}) <Arrow/></a>
                <code>{r.cmd}</code>
              </li>)}</ul>
              <p>Source revision <a href={paper.repository+'/tree/'+paper.revision}><code>{paper.revision.slice(0,12)}</code></a> · <a href="/papers.json">Download hashes</a></p>
            </details>}
          </div>
        </div>
      </section>
      <section className="wrap related" id="related">
        <h2>Related work</h2>
        <div className="papers">
          {related.map(a=><article key={a.href}><p className="topic">{a.by}</p>
            <div><h3><a href={a.href}>{a.title} <Arrow out/></a></h3><p>{a.note}</p></div></article>)}
        </div>
        <a className="line-link" href={path+'references/'}>All references <Arrow/></a>
      </section>
    </main>
    <footer className="wrap"><a className="brand" href="/"><img width="28" height="28" src="/mark.svg" alt=""/>YonedaAI</a>
      <p>{paper.author} <span>·</span> {paper.date}</p>
      <a href="#main">Back to top ↑</a>
    </footer>
  </>
}
