module
import all C13CliqueSixLongRows

/-! Christian Hissibini, private. The off-path neighbor slots of the
shortest long return at a six-clique. -/
namespace Erdos556External.C13CliqueSixOffRows

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueSixLongRows C13CliqueTenRowLedger
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

noncomputable def slots (M : Shortest G f 6) (z : Fin n) : Finset Nat :=
  ((Finset.univ : Finset (Fin (M.length+1))).filter (fun i=>G.adj z (labels M i)=true)).image Fin.val

theorem witnessed (M : Shortest G f 6) (z : Fin n) (q : Nat) :
    q∈slots M z ↔ ∃ i : Fin (M.length+1),i.val=q ∧ G.adj z (labels M i)=true := by
  classical
  simp [slots,Finset.mem_image,Finset.mem_filter,and_comm]

theorem row_count (M : Shortest G f 6) (z : Fin n) :
    (row G (pathSet M) z).card=(slots M z).card := by
  classical
  rw [pathSet,by_image,slots,Finset.card_image_of_injective _ Fin.val_injective]

private theorem fit {M : Shortest G f 6} {z : Fin n} {q : Nat} (has : q∈slots M z) :
    q≤M.length := by
  obtain ⟨i,rfl,_⟩ := (witnessed M z q).mp has
  exact Nat.le_of_lt_succ i.isLt

theorem separated {M : Shortest G f 6} {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    {a b : Nat} (left : a∈slots M z) (right : b∈slots M z) (gap : a+3≤b) :
    M.length-3≤b-a := by
  obtain ⟨i,rfl,ei⟩ := (witnessed M z a).mp left
  obtain ⟨j,rfl,ej⟩ := (witnessed M z b).mp right
  by_contra! short
  have room := j.isLt
  exact C13CliqueSixLongGeometry.spaced M i j gap (by omega)
    out fresh ((G.symm _ _).trans ei) ej

theorem narrow_or_boundary (M : Shortest G f 6) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (∃ a,slots M z⊆Finset.Icc a (a+2)) ∨
    (∃ a c,a+c≤3 ∧ slots M z⊆Finset.Icc 0 a∪Finset.Icc (M.length-c) M.length) := by
  classical
  let S := slots M z
  let p := M.length
  by_cases far : ∃ a∈S,∃ b∈S,a+3≤b
  · right
    obtain ⟨a,ha,b,hb,gap⟩ := far
    have d := separated out fresh ha hb gap
    have fitB := fit hb
    have edges (v : Nat) (hv : v∈S) : v≤3 ∨ p-3≤v := by
      have vFit := fit hv
      by_cases early : v+3≤b
      · have apart := separated out fresh hv hb early
        change v≤p at vFit
        omega
      have endApart := separated out fresh ha hv (by omega)
      change v≤p at vFit
      omega
    let L := S.filter (fun v=>v≤3)
    let R := S.filter (fun v=>p-3≤v)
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

theorem at_most_five (M : Shortest G f 6) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (slots M z).card≤5 := by
  rcases narrow_or_boundary M long out fresh with ⟨a,take⟩|⟨a,c,size,take⟩
  · exact (Finset.card_le_card take).trans (by rw [Nat.card_Icc];omega)
  have h := (Finset.card_le_card take).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc,Nat.card_Icc] at h
  omega

def masks (p : Nat) : Fin 4→Finset Nat :=
  ![{1,2,3,p},{0,p-3,p-2,p-1},{0,1,2,p-1,p},{0,1,p-2,p-1,p}]

theorem shape (M : Shortest G f 6) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex) (large : 4≤(slots M z).card) :
    ∃ i : Fin 4,slots M z⊆masks M.length i := by
  classical
  let p := M.length
  let S := slots M z
  rcases narrow_or_boundary M long out off with ⟨a,take⟩|⟨a,c,budget,take⟩
  · have h := Finset.card_le_card take
    rw [Nat.card_Icc] at h
    omega
  have point (x : Nat) (hx : x∈S) : (x≤a) ∨ (p-c≤x ∧ x≤p) := by
    simpa [p] using (Finset.mem_union.mp (take hx))
  by_cases l : a ≤ 2 ∧ c ≤ 1
  · refine ⟨2,?_⟩
    intro x hx
    have membership := point x hx
    change x∈({0,1,2,p-1,p} : Finset Nat)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  by_cases r : a ≤ 1 ∧ c ≤ 2
  · refine ⟨3,?_⟩
    intro x hx
    have membership := point x hx
    change x∈({0,1,p-2,p-1,p} : Finset Nat)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  rcases (show (a=3 ∧ c=0) ∨ (a=0 ∧ c=3) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases last : 3∈S
    · have no : 0∉S := by
        intro first
        have spread := separated out off first last (by decide : 0+3≤3)
        omega
      refine ⟨0,?_⟩
      intro x hx
      have membership := point x hx
      have excluded : x≠0 := fun eq=>no (eq ▸ hx)
      change x∈({1,2,3,p} : Finset Nat)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    refine ⟨2,?_⟩
    intro x hx
    have membership := point x hx
    have excluded : x≠3 := fun eq=>last (eq ▸ hx)
    change x∈({0,1,2,p-1,p} : Finset Nat)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  by_cases first : p-3∈S
  · have no : p∉S := by
      intro last
      have spread := separated out off first last (by omega)
      omega
    refine ⟨1,?_⟩
    intro x hx
    have membership := point x hx
    have excluded : x≠p := fun eq=>no (eq ▸ hx)
    change x∈({0,p-3,p-2,p-1} : Finset Nat)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  refine ⟨3,?_⟩
  intro x hx
  have membership := point x hx
  have excluded : x≠p-3 := fun eq=>first (eq ▸ hx)
  change x∈({0,1,p-2,p-1,p} : Finset Nat)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem missing_left (M : Shortest G f 6) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (live : 0<(attachments G f z).card) (marked : 2≤(attachments G f M.route.y).card)
    {v : Nat} (low : 2≤v) (hi : v≤3) : v∉slots M z := by
  intro hit
  obtain ⟨i,eq,edge⟩ := (witnessed M z v).mp hit
  obtain ⟨b,a,ne,last,first⟩ := distinct_labels marked live
  exact C13CliqueSixLongGeometry.no_late_attachment M i (by omega) (by omega) z out off edge a b first last ne.symm

theorem missing_right (M : Shortest G f 6) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (live : 0<(attachments G f z).card) (marked : 2≤(attachments G f M.route.x).card)
    {v : Nat} (low : M.length-3≤v) (hi : v ≤ M.length-2) : v∉slots M z := by
  intro hit
  obtain ⟨i,eq,edge⟩ := (witnessed M z v).mp hit
  obtain ⟨a,b,ne,first,last⟩ := distinct_labels marked live
  exact C13CliqueSixLongGeometry.no_early_attachment M i (by omega) (by omega) z out off ((G.symm _ _).trans edge)
    a b first last ne

#print axioms shape
#print axioms at_most_five
end Erdos556External.C13CliqueSixOffRows
