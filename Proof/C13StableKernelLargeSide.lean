module
import all Erdos556External.CliqueKernelClosure
import all Erdos556External.CliqueKernelPaths

/-! Christian Hissibini, private. Reinsert the actual omitted vertex opposite a clique of order 12. -/
namespace Erdos556External.C13StableKernelLargeSide

open Erdos556 RamseyC9
set_option autoImplicit false

theorem reinsert {n : Nat} (colour : Erdos556.EdgeColouring n)
    (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B : List (Fin n)) (aND : A.Nodup) (bND : B.Nodup)
    (aSize : 6≤A.length) (bSize : B.length=12) (apart : ∀ a∈A,∀ b∈B,a≠b)
    (left : ∀ a∈A,∀ b∈A,a≠b → colour a b=blue)
    (right : ∀ a∈B,∀ b∈B,a≠b → colour a b=blue)
    (across : ∀ a∈A,∀ b∈B,colour a b=green)
    (w : Fin n) (freshA : w∉A) (freshB : w∉B)
    (noRedA : ∀ a∈A,colour w a≠red) (noRedB : ∀ b∈B,colour w b≠red)
    (avoid : ¬MonochromaticCycle 13 colour) :
    (w::A).Nodup ∧
    (∀ a∈w::A,∀ b∈w::A,a≠b → colour a b=blue) ∧
    (∀ a∈B,∀ b∈B,colour w a≠green → colour w b≠green → a=b) := by
  classical
  have safe : ¬MonochromaticCycle (2*6+1) colour := avoid
  let H := RamseyC9.colourGraph colour symmetric blue
  let label := BoolDomainTransport.label B
  have once := BoolDomainTransport.label_injective B bND
  have clique (i j : Fin B.length) (different : i≠j) : H.Adj (label i) (label j) :=
    let diff : label i≠label j := fun eq=>different (once eq)
    ⟨diff,right _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt) diff⟩
  have blueUnique (x : Fin n) (hx : x∈B) (y : Fin n) (hy : y∈B)
      (xBlue : colour w x=blue) (yBlue : colour w y=blue) : x=y := by
    by_contra neq
    obtain ⟨i,hi,atI⟩ := List.getElem_of_mem hx
    obtain ⟨j,hj,atJ⟩ := List.getElem_of_mem hy
    let ix : Fin B.length := ⟨i,hi⟩
    let iy : Fin B.length := ⟨j,hj⟩
    have xAt : label ix=x := atI
    have yAt : label iy=y := atJ
    have indices : ix≠iy := by
      intro equal
      exact neq (xAt.symm.trans ((congrArg label equal).trans yAt))
    obtain ⟨P,members⟩ := H.clique_paths (length:=11) label once clique ix iy indices
      (by decide) (by omega)
    have free (k : Fin 12) : P.vertex k≠w := by
      intro equal
      obtain ⟨s,known⟩ := members k
      rw [←equal,known] at freshB
      exact freshB (List.getElem_mem s.isLt)
    have toW : H.Adj (label iy) w := by
      rw [yAt]
      exact ⟨fun eq=>freshB (eq ▸ hy),(symmetric y w).trans yBlue⟩
    have toX : H.Adj w (label ix) := by
      rw [xAt]
      exact ⟨fun eq=>freshB (eq.symm ▸ hx),xBlue⟩
    let Q := P.snoc w free toW
    exact avoid ⟨Q.vertex,Q.injective,blue,fun k=>(H.cycle_embedding_of_closed_path Q toX k).2⟩
  have existsGreen : ∃ x∈B,colour w x=green := by
    by_contra! none
    let x : Fin B.length := ⟨0,by omega⟩
    let y : Fin B.length := ⟨1,by omega⟩
    have xMem : label x∈B := List.getElem_mem x.isLt
    have yMem : label y∈B := List.getElem_mem y.isLt
    have onlyBlue (v : Fin n) (hv : v∈B) : colour w v=blue := by
      have palette := CliqueKernelClosure.colour_palette red green blue (colour w v) rg rb gb
      exact (palette.resolve_left (noRedB v hv)).resolve_left (none v hv)
    have impossible := once (blueUnique (label x) xMem (label y) yMem (onlyBlue _ xMem) (onlyBlue _ yMem))
    have values := congrArg Fin.val impossible
    change 0=1 at values
    omega
  have noneGreen (v : Fin n) (hv : v∈A) : colour w v≠green := by
    rcases CliqueKernelPaths.no_green_side (by decide : 2≤6) colour symmetric green A B
      aND bND (by omega) (by omega) apart across safe w freshA freshB with leftNone | rightNone
    · exact leftNone v hv
    obtain ⟨b,hb,mark⟩ := existsGreen
    exact (rightNone b hb mark).elim
  have blueA (v : Fin n) (hv : v∈A) : colour w v=blue := by
    have palette := CliqueKernelClosure.colour_palette red green blue (colour w v) rg rb gb
    exact (palette.resolve_left (noRedA v hv)).resolve_left (noneGreen v hv)
  refine ⟨List.nodup_cons.mpr ⟨freshA,aND⟩,?_,?_⟩
  · intro x hx y hy unequal
    rcases List.mem_cons.mp hx with hxw | oldX
    · subst x
      rcases List.mem_cons.mp hy with hyw | oldY
      · subst y
        exact (unequal rfl).elim
      exact blueA y oldY
    rcases List.mem_cons.mp hy with hyw | oldY
    · subst y
      exact (symmetric x w).trans (blueA x oldX)
    exact left x oldX y oldY unequal
  intro x hx y hy notGreenX notGreenY
  have onlyBlue (v : Fin n) (hv : v∈B) (notGreen : colour w v≠green) : colour w v=blue := by
    have palette := CliqueKernelClosure.colour_palette red green blue (colour w v) rg rb gb
    exact (palette.resolve_left (noRedB v hv)).resolve_left notGreen
  exact blueUnique x hx y hy (onlyBlue x hx notGreenX) (onlyBlue y hy notGreenY)

set_option pp.fullNames true in
#check @reinsert
#print axioms reinsert

end Erdos556External.C13StableKernelLargeSide
