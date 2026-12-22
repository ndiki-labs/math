module
import all C13Order45MixedPentagons
import all C13Order45TwoPentagons
import all C13Order45PurePentagons
import all C13DenseRimFrom45

/-! Christian Hissibini, private. Exclude the full order-45 odd-girth-five
branch and expose the remaining dense block cases. -/
namespace Erdos556External.C13Order45Pentagon

open RamseyC12 C12RostaFrame C13ShortestOddRim C13TerminalChain
open C12ShortCircumference (relation)
open C13TerminalCutNumbers (floorAt)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false
set_option maxRecDepth 16384

theorem excludes (G : Graph 45) (r : Rim G 5)
    (shorter : MissingShorterOdd G 5) (dense : floorAt 45≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13) : False := by
  obtain ⟨E,e,tailLabel,trail,ledger,tail,seq,seen,count,remainder,endBipartite⟩ :=
    C13Order45Chain.recruit G r shorter dense stable avoid
  let label := tailLabel.trans E.label
  have chain : Chain G e.left label e.removed :=
    seq.symm ▸ Chain.cut E (by decide) (by decide) shorter ledger tail
  by_cases pure : C13Order45MixedNumbers.pureRims e
  · let t := e.removed.length
    have aligned : e.removed=List.replicate t 5 := pure
    have pureChain : Chain G e.left label (List.replicate t 5) := aligned ▸ chain
    by_cases two : t=2
    · have mass := C13TerminalCharges.Chain.size pureChain
      have sizes : e.left=35 := by
        simp [two] at mass
        omega
      have closed (m : Nat) (L : Fin m ↪ Fin 45) (C : Chain G m L [5,5])
          (B : (relation (G.induced L L.injective)).Bipartite) (eq : m=35) : False := by
        subst m
        exact C13Order45TwoPentagons.excludes G L C shorter dense stable avoid B
      exact closed e.left label (by simpa [two] using pureChain) endBipartite sizes
    have greater : 3≤t := by change 2≤t at count;omega
    exact C13Order45PurePentagons.excludes G label pureChain greater shorter dense stable avoid endBipartite
  exact C13Order45MixedPentagons.excludes G e label chain seen pure remainder shorter dense stable avoid endBipartite

#print axioms excludes
end Erdos556External.C13Order45Pentagon
