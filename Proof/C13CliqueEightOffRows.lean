module
import all C13CliqueEightLongRows

/-! Christian Hissibini, private. Classify the three-neighbor rows
that contribute the bonus outside the shortest long return. -/
namespace Erdos556External.C13CliqueEightOffRows

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueEightLongRows
open C13CliqueTenRowLedger
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 8 ↪ Fin n}

noncomputable def slots (M : Shortest G f 4) (z : Fin n) : Finset Nat :=
  ((Finset.univ : Finset (Fin (M.length+1))).filter (fun i=>G.adj z (labels M i)=true)).image Fin.val

theorem witnessed (M : Shortest G f 4) (z : Fin n) (q : Nat) :
    q∈slots M z ↔ ∃ i : Fin (M.length+1),i.val=q ∧ G.adj z (labels M i)=true := by
  classical
  simp [slots,Finset.mem_image,Finset.mem_filter,and_comm]

theorem row_count (M : Shortest G f 4) (z : Fin n) :
    (row G (pathSet M) z).card=(slots M z).card := by
  classical
  rw [pathSet,by_image,slots,Finset.card_image_of_injective _ Fin.val_injective]

private theorem fit {M : Shortest G f 4} {z : Fin n} {q : Nat} (has : q∈slots M z) :
    q≤M.length := by
  obtain ⟨i,rfl,_⟩ := (witnessed M z q).mp has
  exact Nat.le_of_lt_succ i.isLt

private theorem separated {M : Shortest G f 4} {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    {a b : Nat} (left : a∈slots M z) (right : b∈slots M z) (gap : a+3≤b) :
    M.length-1≤b-a := by
  obtain ⟨i,rfl,ei⟩ := (witnessed M z a).mp left
  obtain ⟨j,rfl,ej⟩ := (witnessed M z b).mp right
  by_contra! short
  have room := j.isLt
  exact C13CliqueEightLongGeometry.spaced M i j gap (by omega)
    out fresh ((G.symm _ _).trans ei) ej

private theorem narrow_or_boundary (M : Shortest G f 4) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (∃ a,slots M z⊆Finset.Icc a (a+2)) ∨
    slots M z⊆({0,1,M.length} : Finset Nat) ∨
    slots M z⊆({0,M.length-1,M.length} : Finset Nat) := by
  classical
  let S := slots M z
  let p := M.length
  by_cases far : ∃ a∈S,∃ b∈S,a+3≤b
  · right
    obtain ⟨a,ha,b,hb,gap⟩ := far
    have d := separated out fresh ha hb gap
    have fitB := fit hb
    have edges (v : Nat) (hv : v∈S) : v=0 ∨ v=1 ∨ v=p-1 ∨ v=p := by
      have vFit := fit hv
      by_cases early : v+3≤b
      · have apart := separated out fresh hv hb early
        change v≤p at vFit
        omega
      have endApart := separated out fresh ha hv (by omega)
      change v≤p at vFit
      omega
    by_cases one : 1∈S
    · left
      intro v hv
      have allowed := edges v hv
      have no : v≠p-1 := by
        intro bad
        have apart := separated out fresh one hv (by omega)
        omega
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    right
    intro v hv
    have allowed := edges v hv
    have no : v≠1 := by rintro rfl;exact one hv
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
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

private theorem triple_cap (a b c : Nat) : ({a,b,c} : Finset Nat).card≤3 := by
  have h := Finset.card_insert_le a ({b,c} : Finset Nat)
  have j := Finset.card_insert_le b ({c} : Finset Nat)
  simp only [Finset.card_singleton] at j
  omega

theorem at_most_three (M : Shortest G f 4) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (slots M z).card≤3 := by
  rcases narrow_or_boundary M long out fresh with ⟨a,take⟩|take|take
  · exact (Finset.card_le_card take).trans (by rw [Nat.card_Icc];omega)
  · exact (Finset.card_le_card take).trans (triple_cap _ _ _)
  exact (Finset.card_le_card take).trans (triple_cap _ _ _)

private theorem around_endpoints (M : Shortest G f 4) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (live : 0<(attachments G f z).card) :
    (∀ v∈slots M z,v≤2 ∨ M.length-1≤v) ∨ (∀ v∈slots M z,v≤1 ∨ M.length-2≤v) := by
  classical
  obtain ⟨b,has⟩ := Finset.card_pos.mp live
  have contact := attached has
  by_cases same : b=M.route.a
  · right
    intro v hv
    obtain ⟨i,rfl,edge⟩ := (witnessed M z v).mp hv
    by_contra! no
    exact C13CliqueEightLongGeometry.no_late_attachment M i (by omega) (by omega)
      z out fresh edge b M.route.b contact M.route.last (same.symm ▸ M.route.distinct)
  left
  intro v hv
  obtain ⟨i,rfl,edge⟩ := (witnessed M z v).mp hv
  by_contra! no
  exact C13CliqueEightLongGeometry.no_early_attachment M i (by omega) (by omega) z out fresh
    ((G.symm _ _).trans edge) M.route.a b M.route.first contact (Ne.symm same)

theorem triple (M : Shortest G f 4) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (live : 0<(attachments G f z).card) (three : (slots M z).card=3) :
    slots M z={0,1,2} ∨ slots M z={M.length-2,M.length-1,M.length} ∨
    slots M z={0,1,M.length} ∨ slots M z={0,M.length-1,M.length} := by
  classical
  let S := slots M z
  let p := M.length
  change S.card=3 at three
  rcases narrow_or_boundary M long out fresh with ⟨a,subset⟩|subset|subset
  · have size : (Finset.Icc a (a+2)).card=3 := by rw [Nat.card_Icc];omega
    have eq : S=Finset.Icc a (a+2) := Finset.eq_of_subset_of_card_le subset (by omega)
    have first : a∈S := by rw [eq];simp
    have last : a+2∈S := by rw [eq];simp
    have endFit := fit last
    rcases around_endpoints M out fresh live with early|late
    · have low := early a first
      have high := early (a+2) last
      have zero : a=0 := by omega
      left
      change S={0,1,2}
      rw [eq,zero]
      decide +kernel
    have low := late a first
    have high := late (a+2) last
    have start : a=p-2 := by omega
    right;left
    change S={p-2,p-1,p}
    rw [eq,start]
    ext v
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  · exact Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le subset
      ((triple_cap _ _ _).trans_eq three.symm))))
  exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le subset
    ((triple_cap _ _ _).trans_eq three.symm))))

#print axioms at_most_three
#print axioms triple
end Erdos556External.C13CliqueEightOffRows
