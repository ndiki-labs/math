module
import all C13CliqueTenLongGeometry
import all C13CliqueEdgeLedger

/-! Christian Hissibini, private. Row bounds on and off the shortest
long route, used in its edge budget. -/
namespace Erdos556External.C13CliqueTenLongRows

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenLongGeometry
set_option autoImplicit false
set_option maxRecDepth 16384

theorem path_edge {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (i j : Fin (M.length+1))
    (edge : G.adj (M.route.path.vertex i) (M.route.path.vertex j)=true) :
    (i.val+1=j.val ∨ j.val+1=i.val) ∨
      (i.val=0 ∧ j.val=M.length) ∨ (j.val=0 ∧ i.val=M.length) := by
  have forward (a b : Fin (M.length+1)) (order : a.val < b.val)
      (edge : G.adj (M.route.path.vertex a) (M.route.path.vertex b)=true) :
      a.val+1=b.val ∨ a.val=0 ∧ b.val=M.length := by
    by_cases next : a.val+1=b.val
    · exact Or.inl next
    right
    by_contra! internal
    have top := b.isLt
    exact chord M a b (by omega) (by omega) edge
  by_cases ord : i.val < j.val
  · exact (forward i j ord edge).elim (fun x=>Or.inl (Or.inl x)) (fun h=>Or.inr (Or.inl h))
  have other : j.val < i.val := by
    by_contra! not
    have e : i=j := Fin.ext (by omega)
    subst j
    rw [G.loopless] at edge
    cases edge
  exact (forward j i other ((G.symm _ _).trans edge)).elim (fun x=>Or.inl (Or.inr x))
    (fun h=>Or.inr (Or.inr h))

theorem safe_neighborhood {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (long : 11≤M.length)
    (i : Fin (M.length+1)) (left : 2 ≤ i.val) (right : i.val+2≤M.length)
    {z : Fin n} (zOut : z∉Set.range f) (marked : Multiple G f z) :
    ¬G.adj (M.route.path.vertex i) z=true := by
  intro edge
  by_cases inside : z∈Set.range M.route.path.vertex
  · obtain ⟨j,rfl⟩ := inside
    have endpoint : j.val=0 ∨ j.val=M.length := by
      by_contra! inner
      have jFit := j.isLt
      exact no_internal_multiple M long j (by omega) (by omega) marked
    rcases endpoint with h|h <;>
      rcases path_edge M i j edge with near|outside <;> omega
  let A := attachments G f z
  have plenty : ({M.route.a} : Finset (Fin 10)).card<A.card := by
    simpa [A] using (show 1<(attachments G f z).card by omega)
  obtain ⟨b,hb,different⟩ := Finset.exists_mem_notMem_of_card_lt_card plenty
  have distinct : M.route.a≠b := (by simpa using different : b≠M.route.a).symm
  exact no_early_attachment M i (by omega) right z zOut inside edge M.route.a b
    M.route.first (attached hb) distinct

theorem no_attachment_to_interior {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (long : 11≤M.length)
    (start : Multiple G f M.route.x) (finish : Multiple G f M.route.y)
    (i : Fin (M.length+1)) (left : 0 < i.val) (right : i.val<M.length)
    {z : Fin n} (outside : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (live : 0<(attachments G f z).card) : ¬G.adj z (M.route.path.vertex i)=true := by
  intro edge
  by_cases early : i.val+2≤M.length
  · obtain ⟨a,b,ne,atStart,touch⟩ := distinct_labels start live
    exact no_early_attachment M i left early z outside fresh ((G.symm _ _).trans edge)
      a b atStart touch ne
  obtain ⟨b,a,ne,atEnd,touch⟩ := distinct_labels finish live
  exact no_late_attachment M i (by omega) right z outside fresh edge a b touch atEnd ne.symm

theorem bounded_on_path {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (S : Finset (Fin (M.length+1))) (i : Fin (M.length+1)) :
    ((S.filter (fun j=>G.adj (M.route.path.vertex i) (M.route.path.vertex j)=true))).card≤2 := by
  classical
  let N := S.filter (fun j=>G.adj (M.route.path.vertex i) (M.route.path.vertex j)=true)
  have pair (a b : Nat) (all : ∀ j∈N,j.val=a ∨ j.val=b) : N.card≤2 := by
    have sub : N.image Fin.val⊆({a,b} : Finset Nat) := by
      intro z hz
      obtain ⟨j,mem,rfl⟩ := Finset.mem_image.mp hz
      simpa using all j mem
    have cap := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at cap
    exact cap.trans ((Finset.card_insert_le _ _).trans (by simp))
  by_cases first : i.val=0
  · apply pair 1 M.length
    intro j hj
    have h := path_edge M i j (Finset.mem_filter.mp hj).2
    omega
  by_cases last : i.val=M.length
  · apply pair (M.length-1) 0
    intro j hj
    have h := path_edge M i j (Finset.mem_filter.mp hj).2
    have top := j.isLt
    omega
  apply pair (i.val-1) (i.val+1)
  intro j hj
  have h := path_edge M i j (Finset.mem_filter.mp hj).2
  omega

theorem bounded_off_path {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (S : Finset (Fin (M.length+1))) (z : Fin n)
    (outside : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (S.filter (fun j=>G.adj z (M.route.path.vertex j)=true)).card≤3 := by
  classical
  apply C13CliqueEdgeLedger.narrow
  intro i hi j hj
  by_contra! far
  exact spaced M j i (by omega) outside fresh ((G.symm _ _).trans (Finset.mem_filter.mp hj).2)
    (Finset.mem_filter.mp hi).2

#print axioms path_edge
#print axioms safe_neighborhood
#print axioms no_attachment_to_interior
#print axioms bounded_on_path
#print axioms bounded_off_path
end Erdos556External.C13CliqueTenLongRows
