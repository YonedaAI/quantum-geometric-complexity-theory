import type { Metadata } from 'next'
import paper from '../generated/paper.json'
import './globals.css'

const title = 'Partial results toward P ≠ NP | YonedaAI'
const description = 'A superlinear SAT circuit bound, exponentially many errors and an exact rank criterion for P ≠ NP. Explore the paper and Lean 4 proofs by Matthew Long.'

export const metadata: Metadata = {
  metadataBase: new URL(paper.url),
  title, description,
  icons: {icon:'/mark.svg'},
  alternates: {canonical:'/'},
  authors: [{name:paper.author}],
  openGraph: {
    type:'website', title, description, siteName:'YonedaAI', url:'/',
    images:[{url:'/cover.png', width:1200, height:630, alt:'Partial results toward P ≠ NP, with a projection of two phases'}]
  },
  twitter: { card:'summary_large_image', title, description, images:['/cover.png'] }
}

export default function Layout({ children }: { children: React.ReactNode }) {
  return <html lang="en">
    <head>
      <link rel="stylesheet" href="/type.css" />
      <link rel="preload" as="font" href="/fonts/newsreader-latin-wght-normal.woff2" type="font/woff2" crossOrigin="anonymous"/>
      <link rel="preload" as="font" href="/fonts/dm-sans-latin-wght-normal.woff2" type="font/woff2" crossOrigin="anonymous"/>
    </head>
    <body>{children}</body>
  </html>
}
