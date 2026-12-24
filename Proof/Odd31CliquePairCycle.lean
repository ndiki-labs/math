module
import all Odd31DeficitHamilton

namespace Erdos556External.Odd31CliquePairCycle
open RamseyC9 SimpleGraph
open ActualCoreComponents ShortRemainderDense EdgeDeficitBudget
set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem exact_cycle {N : Nat} (G : Graph N) (U : List (Fin N)) (once : U.Nodup)
    (size : U.length=61) (perfect : (missing G).edgeCountIn U=0)
    (x z : Fin N) (apart : x≠z) (xo : x∉U) (zo : z∉U) (xz : G.Adj x z)
    (xDegree : 2≤G.degreeIn U x) (zDegree : 2≤G.degreeIn U z) :
    ExteriorBlockReduction.ContainsExact G 63 := by
  classical
  obtain ⟨a,aIn,xa⟩ : ∃ a∈U,G.Adj x a := by
    by_contra! gone
    have zero := CutEdgeBudget.degree_zero G U x gone
    omega
  obtain ⟨b,bIn,zb,ba⟩ : ∃ b∈U,G.Adj z b ∧ b≠a := by
    by_contra! gone
    have one : G.degreeIn U z≤1 := by
      apply CutEdgeBudget.simple_degree_le_one G U once z
      intro y hy w hw zy zw
      exact (gone y hy zy).trans (gone w hw zw).symm
    omega
  let V := {v : Fin N // v∈U}
  have minimum (v) (hv : v∈U) : 60≤G.degreeIn U v := by
    have total := degrees_partition G U v
    rw [DominantColourDensity.distinct_other_count U once v hv,size] at total
    have deleted := (missing G).edgeCountIn_erase hv
    omega
  obtain ⟨room,choose⟩ := Odd31DeficitHamilton.view_orders_of_budget G U once
    (by decide : 1≤60) (by omega) minimum (fun r lo hi=>by omega)
  let start : V := ⟨a,aIn⟩
  let finish : V := ⟨b,bIn⟩
  obtain ⟨W⟩ := choose start finish (fun eq=>ba (congrArg Subtype.val eq).symm)
  have card : Fintype.card V=61 := (family_order U once).trans size
  let labels (i : Fin 61) : Fin N := (W.vertex (Fin.cast card.symm i)).val
  have injective : Function.Injective labels := by
    intro i j eq
    have same := W.vertex.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card V)=>k.val) same)
  have firstAt : labels 0=a := congrArg Subtype.val W.starts
  have lastAt : labels (Fin.last 60)=b := by
    have eq : Fin.cast card.symm (Fin.last 60)=⟨Fintype.card V-1,by omega⟩ :=
      Fin.ext (by simp;omega)
    unfold labels
    rw [eq,W.ends]
  have steps (i : Fin 60) : G.Adj (labels i.castSucc) (labels i.succ) := by
    have room : i.val+1<Fintype.card V := by rw [card];have := i.isLt;omega
    exact W.edge i.val room
  let P : G.SimplePath 60 a b := ⟨labels,injective,firstAt,lastAt,steps⟩
  have bz : b≠z := fun eq=>zo (eq ▸ bIn)
  have bx : b≠x := fun eq=>xo (eq ▸ bIn)
  have za : z≠a := fun eq=>zo (eq.symm ▸ aIn)
  have xaNe : x≠a := fun eq=>xo (eq.symm ▸ aIn)
  let lab (i : Fin 4) : Fin N := [b,z,x,a][i.val]
  have unique : Function.Injective lab := by
    intro i j equal
    fin_cases i <;> fin_cases j <;>
      simp_all [lab,bz.symm,bx.symm,ba.symm,za.symm,xaNe.symm,apart.symm]
  have link (i : Fin 3) : G.Adj (lab i.castSucc) (lab i.succ) := by
    fin_cases i
    · exact G.symmetric zb
    · exact G.symmetric xz
    · exact xa
  let R : G.SimplePath 3 b a := ⟨lab,unique,rfl,rfl,link⟩
  apply G.cycle_of_two_paths P R (by decide) (by decide)
  intro i j early late
  have inU : P.vertex i∈U := (W.vertex (Fin.cast card.symm i)).property
  have whereJ : j=0 ∨ j=1 ∨ j=2 := by
    change j.val<3 at late
    rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 by omega) with a|b|c
    · exact Or.inl (Fin.ext a)
    · exact Or.inr (Or.inl (Fin.ext b))
    · exact Or.inr (Or.inr (Fin.ext c))
  rcases whereJ with rfl|rfl|rfl
  · change P.vertex i≠b
    intro atB
    have hits := P.injective (atB.trans P.last.symm)
    have value := congrArg Fin.val hits
    change i.val=60 at value
    omega
  · change P.vertex i≠z
    exact fun eq=>zo (eq ▸ inU)
  · change P.vertex i≠x
    exact fun eq=>xo (eq ▸ inU)

#print axioms exact_cycle
end Erdos556External.Odd31CliquePairCycle
