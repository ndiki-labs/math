module
import all C13Order47TriangleTwelveCoreData0
import all C13Order47TriangleTwelveCoreData1
import all C13Order47TriangleTwelveCoreData2
import all C13Order47TriangleTwelveCoreData3
import all C13Order47TriangleTwelveCoreData4
import all C13Order47TriangleTwelveCoreData5
import all C13Order47TriangleTwelveCoreData6
import all C13Order47TriangleTwelveCoreData7
import all C13Order47TriangleTwelveCoreData8
import all C13Order47TriangleTwelveCoreData9
import all C13Order47TriangleTwelveCoreData10
import all C13Order47TriangleTwelveCoreData11
import all C13Order47TriangleTwelveCoreReal

/-! The certificate covers every maximal chord code occurring in the
actual return, including the possibility that there is no chord. -/
namespace Erdos556External.C13Order47TriangleTwelveCoreCheck

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueChordCap (pathSet present)
open C13CliqueNineShortBudget (cliqueSet)
open C13SmallCliqueMarkedBlocks (threshold)
open C13Order43MotifEmbedding (ModeOf)
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem coverage (c : Fin 65) (ok : c.val=64 ∨ C13Order45MaxChord.skip c.val≤7) :
    c.val=0 ∨ ∃ rules stock tree, Verified c.val rules stock tree := by
  fin_cases c
  · exact .inl rfl
  · exact .inr evidence1
  · exact .inr evidence2
  · exact .inr evidence3
  · exact .inr evidence4
  · exact .inr evidence5
  · exact .inr evidence6
  · exact .inr evidence7
  · exact .inr evidence8
  · exact .inr evidence9
  · exact .inr evidence10
  · exact .inr evidence11
  · exact .inr evidence12
  · exact .inr evidence13
  · exact .inr evidence14
  · nomatch (show False from (by decide : ¬(15=64 ∨ C13Order45MaxChord.skip 15≤7)) ok)
  · exact .inr evidence16
  · exact .inr evidence17
  · exact .inr evidence18
  · exact .inr evidence19
  · exact .inr evidence20
  · exact .inr evidence21
  · nomatch (show False from (by decide : ¬(22=64 ∨ C13Order45MaxChord.skip 22≤7)) ok)
  · nomatch (show False from (by decide : ¬(23=64 ∨ C13Order45MaxChord.skip 23≤7)) ok)
  · exact .inr evidence24
  · exact .inr evidence25
  · exact .inr evidence26
  · exact .inr evidence27
  · exact .inr evidence28
  · nomatch (show False from (by decide : ¬(29=64 ∨ C13Order45MaxChord.skip 29≤7)) ok)
  · nomatch (show False from (by decide : ¬(30=64 ∨ C13Order45MaxChord.skip 30≤7)) ok)
  · nomatch (show False from (by decide : ¬(31=64 ∨ C13Order45MaxChord.skip 31≤7)) ok)
  · exact .inr evidence32
  · exact .inr evidence33
  · exact .inr evidence34
  · exact .inr evidence35
  · nomatch (show False from (by decide : ¬(36=64 ∨ C13Order45MaxChord.skip 36≤7)) ok)
  · nomatch (show False from (by decide : ¬(37=64 ∨ C13Order45MaxChord.skip 37≤7)) ok)
  · nomatch (show False from (by decide : ¬(38=64 ∨ C13Order45MaxChord.skip 38≤7)) ok)
  · nomatch (show False from (by decide : ¬(39=64 ∨ C13Order45MaxChord.skip 39≤7)) ok)
  · exact .inr evidence40
  · exact .inr evidence41
  · exact .inr evidence42
  · nomatch (show False from (by decide : ¬(43=64 ∨ C13Order45MaxChord.skip 43≤7)) ok)
  · nomatch (show False from (by decide : ¬(44=64 ∨ C13Order45MaxChord.skip 44≤7)) ok)
  · nomatch (show False from (by decide : ¬(45=64 ∨ C13Order45MaxChord.skip 45≤7)) ok)
  · nomatch (show False from (by decide : ¬(46=64 ∨ C13Order45MaxChord.skip 46≤7)) ok)
  · nomatch (show False from (by decide : ¬(47=64 ∨ C13Order45MaxChord.skip 47≤7)) ok)
  · exact .inr evidence48
  · exact .inr evidence49
  · nomatch (show False from (by decide : ¬(50=64 ∨ C13Order45MaxChord.skip 50≤7)) ok)
  · nomatch (show False from (by decide : ¬(51=64 ∨ C13Order45MaxChord.skip 51≤7)) ok)
  · nomatch (show False from (by decide : ¬(52=64 ∨ C13Order45MaxChord.skip 52≤7)) ok)
  · nomatch (show False from (by decide : ¬(53=64 ∨ C13Order45MaxChord.skip 53≤7)) ok)
  · nomatch (show False from (by decide : ¬(54=64 ∨ C13Order45MaxChord.skip 54≤7)) ok)
  · nomatch (show False from (by decide : ¬(55=64 ∨ C13Order45MaxChord.skip 55≤7)) ok)
  · exact .inr evidence56
  · nomatch (show False from (by decide : ¬(57=64 ∨ C13Order45MaxChord.skip 57≤7)) ok)
  · nomatch (show False from (by decide : ¬(58=64 ∨ C13Order45MaxChord.skip 58≤7)) ok)
  · nomatch (show False from (by decide : ¬(59=64 ∨ C13Order45MaxChord.skip 59≤7)) ok)
  · nomatch (show False from (by decide : ¬(60=64 ∨ C13Order45MaxChord.skip 60≤7)) ok)
  · nomatch (show False from (by decide : ¬(61=64 ∨ C13Order45MaxChord.skip 61≤7)) ok)
  · nomatch (show False from (by decide : ¬(62=64 ∨ C13Order45MaxChord.skip 62≤7)) ok)
  · nomatch (show False from (by decide : ¬(63=64 ∨ C13Order45MaxChord.skip 63≤7)) ok)
  · exact .inr evidence64

theorem actualCap {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (length : T.route.length=12) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList≤34 ∨
      ∃ P : C13Order45MaxChord.Pick T, (P.code=28 ∨ P.code=35) ∧
        G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList≤35 := by
  let v : ModeOf T 1 := ⟨length.symm,by rw [tri];decide⟩
  rcases C13Order45MaxChord.recruit T with empty|hit
  · have checked := coverage 64 (.inl rfl)
    rcases checked with impossible|⟨rules,stock,tree,proof⟩
    · contradiction
    have paid := realCap tri length avoid 64
      (fun h=>False.elim (by omega)) (fun i hi=>False.elim (by rw [empty] at hi;exact Finset.notMem_empty _ hi))
      proof
    exact .inl paid
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  let c : Fin 65 := ⟨P.code,by omega⟩
  have small := C13Order45MaxChord.small P
  rw [show threshold T.a=9 by rw [tri];decide] at small
  rcases coverage c (.inr small) with zero|⟨rules,stock,tree,proof⟩
  · have eq : P.code=0 := zero
    have fixed := actualChord v P
    have actual : Live G (C13Order43MotifEmbedding.embedding v) (force 0) := by rw [←eq];exact fixed
    exact False.elim (noRule (basics v) (fun _=>actual) avoid (avoidsFour tri) bad0 actual actual)
  have paid := realCap tri length avoid c.val (fun _=>actualChord v P)
    (fun i hi=>⟨codeFit,P.maximal i hi⟩) proof
  change G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList≤cap P.code at paid
  by_cases exceptional : P.code=28 ∨ P.code=35
  · exact .inr ⟨P,exceptional,by simpa [cap,exceptional] using paid⟩
  exact .inl (by simpa [cap,exceptional] using paid)

#print axioms actualCap
end Erdos556External.C13Order47TriangleTwelveCoreCheck
