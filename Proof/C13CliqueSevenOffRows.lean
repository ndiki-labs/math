module
import all C13CliqueSevenLongRows

/-! Christian Hissibini, private. The off-path neighbor slots of the
shortest long return at a seven-clique. -/
namespace Erdos556External.C13CliqueSevenOffRows

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueSevenLongRows C13CliqueTenRowLedger
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

noncomputable def slots (M : Shortest G f 5) (z : Fin n) : Finset Nat :=
  ((Finset.univ : Finset (Fin (M.length+1))).filter (fun i=>G.adj z (labels M i)=true)).image Fin.val

theorem witnessed (M : Shortest G f 5) (z : Fin n) (q : Nat) :
    q∈slots M z ↔ ∃ i : Fin (M.length+1),i.val=q ∧ G.adj z (labels M i)=true := by
  classical
  simp [slots,Finset.mem_image,Finset.mem_filter,and_comm]

theorem row_count (M : Shortest G f 5) (z : Fin n) :
    (row G (pathSet M) z).card=(slots M z).card := by
  classical
  rw [pathSet,by_image,slots,Finset.card_image_of_injective _ Fin.val_injective]

private theorem fit {M : Shortest G f 5} {z : Fin n} {q : Nat} (has : q∈slots M z) :
    q≤M.length := by
  obtain ⟨i,rfl,_⟩ := (witnessed M z q).mp has
  exact Nat.le_of_lt_succ i.isLt

theorem separated {M : Shortest G f 5} {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    {a b : Nat} (left : a∈slots M z) (right : b∈slots M z) (gap : a+3≤b) :
    M.length-2≤b-a := by
  obtain ⟨i,rfl,ei⟩ := (witnessed M z a).mp left
  obtain ⟨j,rfl,ej⟩ := (witnessed M z b).mp right
  by_contra! short
  have room := j.isLt
  exact C13CliqueSevenLongGeometry.spaced M i j gap (by omega)
    out fresh ((G.symm _ _).trans ei) ej

theorem narrow_or_boundary (M : Shortest G f 5) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (∃ a,slots M z⊆Finset.Icc a (a+2)) ∨
    (∃ a c,a+c≤2 ∧ slots M z⊆Finset.Icc 0 a∪Finset.Icc (M.length-c) M.length) := by
  classical
  let S := slots M z
  let p := M.length
  by_cases far : ∃ a∈S,∃ b∈S,a+3≤b
  · right
    obtain ⟨a,ha,b,hb,gap⟩ := far
    have d := separated out fresh ha hb gap
    have fitB := fit hb
    have edges (v : Nat) (hv : v∈S) : v≤2 ∨ p-2≤v := by
      have vFit := fit hv
      by_cases early : v+3≤b
      · have apart := separated out fresh hv hb early
        change v≤p at vFit
        omega
      have endApart := separated out fresh ha hv (by omega)
      change v≤p at vFit
      omega
    let L := S.filter (fun v=>v≤2)
    let R := S.filter (fun v=>p-2≤v)
    have lNonempty : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,by omega⟩⟩
    have rNonempty : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩
    let x := L.max' lNonempty
    let y := R.min' rNonempty
    have xL := Finset.max'_mem L lNonempty
    have yR := Finset.min'_mem R rNonempty
    obtain ⟨xS,xBound⟩ := Finset.mem_filter.mp xL
    obtain ⟨yS,yBound⟩ := Finset.mem_filter.mp yR
    have yFit := fit yS
    have apart := separated out fresh xS yS (by omega)
    refine ⟨x,p-y,by omega,?_⟩
    intro t ht
    rcases edges t ht with left|right
    · have here : t∈L := Finset.mem_filter.mpr ⟨ht,left⟩
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _,L.le_max' _ here⟩)
    have here : t∈R := Finset.mem_filter.mpr ⟨ht,right⟩
    have before := R.min'_le _ here
    have top := fit ht
    exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,top⟩)
  left
  by_cases empty : S=∅
  · exact ⟨0,by simp [show slots M z=S from rfl,empty]⟩
  have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  let a := S.min' nonempty
  have aS := S.min'_mem nonempty
  refine ⟨a,?_⟩
  intro v hv
  have low := S.min'_le v hv
  have high : ¬a+3≤v := fun gap=>far ⟨a,aS,v,hv,gap⟩
  exact Finset.mem_Icc.mpr ⟨low,by omega⟩

theorem at_most_four (M : Shortest G f 5) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (slots M z).card≤4 := by
  rcases narrow_or_boundary M long out fresh with ⟨a,take⟩|⟨a,c,size,take⟩
  · exact (Finset.card_le_card take).trans (by rw [Nat.card_Icc];omega)
  have h := (Finset.card_le_card take).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc,Nat.card_Icc] at h
  omega

theorem quadruple (M : Shortest G f 5) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (count : 4≤(slots M z).card) :
    slots M z={0,1,2,M.length} ∨ slots M z={0,1,M.length-1,M.length} ∨
      slots M z={0,M.length-2,M.length-1,M.length} := by
  rcases narrow_or_boundary M long out fresh with ⟨a,take⟩|⟨a,c,size,take⟩
  · have h := Finset.card_le_card take
    rw [Nat.card_Icc] at h
    omega
  let P := Finset.Icc 0 a∪Finset.Icc (M.length-c) M.length
  have maxCard : P.card≤a+c+2 := by
    have h := Finset.card_union_le (Finset.Icc 0 a) (Finset.Icc (M.length-c) M.length)
    rw [Nat.card_Icc,Nat.card_Icc] at h
    exact h.trans (by omega)
  have count' := Finset.card_le_card take
  change _≤P.card at count'
  have both : a+c=2 := by omega
  have eq : slots M z=P := Finset.eq_of_subset_of_card_le take (by omega)
  rw [eq]
  rcases (show (a=2 ∧ c=0) ∨ (a=1 ∧ c=1) ∨ (a=0 ∧ c=2) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    ext k
    simp only [P,Finset.mem_union,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  · right;left
    ext k
    simp only [P,Finset.mem_union,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  right;right
  ext k
  simp only [P,Finset.mem_union,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
  omega

#print axioms at_most_four
#print axioms quadruple
end Erdos556External.C13CliqueSevenOffRows
