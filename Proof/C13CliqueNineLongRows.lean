module
import all C13CliqueNineLongGeometry
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. The three types of rows on a
shortest long return at a nine-clique. -/
namespace Erdos556External.C13CliqueNineLongRows

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueNineLongGeometry
open C13CliqueTenRowLedger
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 9 ↪ Fin n}

def labels (M : Shortest G f 3) : Fin (M.length+1) ↪ Fin n :=
  ⟨M.route.path.vertex,M.route.path.injective⟩

noncomputable def pathSet (M : Shortest G f 3) : Finset (Fin n) := Finset.univ.map (labels M)

theorem in_path (M : Shortest G f 3) (x : Fin n) :
    x∈pathSet M ↔ x∈Set.range M.route.path.vertex := by simp [pathSet,labels,Set.mem_range]

private def edgeAllowed (p : Nat) (i j : Fin (p+1)) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i.val+2 ≤ j.val ∧ p ≤ j.val-i.val+1) ∨ (j.val+2 ≤ i.val ∧ p ≤ i.val-j.val+1)

private instance (p : Nat) (i j : Fin (p+1)) : Decidable (edgeAllowed p i j) :=
  by unfold edgeAllowed; infer_instance

private theorem path_allowed (M : Shortest G f 3) (i j : Fin (M.length+1))
    (e : G.adj (labels M i) (labels M j)=true) : edgeAllowed M.length i j := by
  have upper (a b : Fin (M.length+1)) (order : a.val < b.val)
      (edge : G.adj (labels M a) (labels M b)=true) :
      a.val+1=b.val ∨ (a.val+2 ≤ b.val ∧ M.length ≤ b.val-a.val+1) := by
    by_cases consecutive : a.val+1=b.val
    · exact Or.inl consecutive
    right
    have top := b.isLt
    refine ⟨by omega,?_⟩
    by_contra! below
    exact chord M a b (by omega) (by omega) edge
  unfold edgeAllowed
  by_cases earlier : i.val < j.val
  · rcases upper i j earlier e with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr (Or.inl h))
  have later : j.val < i.val := by
    by_contra! no
    have eq : i=j := Fin.ext (by omega)
    simp [eq,G.loopless] at e
  rcases upper j i later ((G.symm _ _).trans e) with h|h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (Or.inr h))

private theorem path_arithmetic : ∀ p : Fin 50,11 ≤ p.val →
    (∑ i : Fin (p.val+1),((Finset.univ : Finset (Fin (p.val+1))).filter (edgeAllowed p.val i)).card)
      ≤2*(p.val+3) := by decide +kernel

theorem path_edges (M : Shortest G f 3) (lo : 11 ≤ M.length) (hi : M.length ≤ 49) :
    G.edgeCountIn (pathSet M).toList ≤ M.length+3 := by
  classical
  let P := pathSet M
  let e := labels M
  have compare (i : Fin (M.length+1)) : (row G P (e i)).card≤
      ((Finset.univ : Finset (Fin (M.length+1))).filter (edgeAllowed M.length i)).card := by
    change (row G (Finset.univ.map e) (e i)).card≤_
    rw [by_image]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,path_allowed M _ _ (Finset.mem_filter.mp hj).2⟩
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (M.length+1)))) (fun i _=>compare i)
  have fromPaths := C13PartitionEdgeLedger.diagonal G P
  rw [directed_rows] at fromPaths
  change (∑ x∈Finset.univ.map e,(row G P x).card)=_ at fromPaths
  rw [Finset.sum_map] at fromPaths
  have numeric := path_arithmetic ⟨M.length,by omega⟩ lo
  change (∑ i : Fin (M.length+1),
    ((Finset.univ : Finset (Fin (M.length+1))).filter (edgeAllowed M.length i)).card)
      ≤ 2*(M.length+3) at numeric
  change G.edgeCountIn P.toList ≤ M.length+3
  omega

theorem attached_on_path (M : Shortest G f 3) :
    ((pathSet M).filter (fun x=>0 < (attachments G f x).card)).card ≤ 6 := by
  classical
  let L := labels M
  let S := (Finset.univ : Finset (Fin (M.length+1))).filter (fun i=>0 < (attachments G f (L i)).card)
  have rename : (pathSet M).filter (fun x=>0 < (attachments G f x).card)=S.map L := by
    ext x
    simp [pathSet,S,L,Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  rw [rename,Finset.card_map]
  have sub : S.image Fin.val ⊆ ({0,1,2,M.length-2,M.length-1,M.length} : Finset Nat) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have active : 0 < (attachments G f (M.route.path.vertex i)).card := (Finset.mem_filter.mp hi).2
    have top := i.isLt
    by_cases room : 3 ≤ i.val ∧ 3 ≤ M.length-i.val
    · have h := no_attachment M i room.1 room.2 (by omega)
      omega
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have cap := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at cap
  have card := Finset.card_insert_le 0 ({1,2,M.length-2,M.length-1,M.length} : Finset Nat)
  have card' := Finset.card_insert_le 1 ({2,M.length-2,M.length-1,M.length} : Finset Nat)
  have card'' := Finset.card_insert_le 2 ({M.length-2,M.length-1,M.length} : Finset Nat)
  have card''' := Finset.card_insert_le (M.length-2) ({M.length-1,M.length} : Finset Nat)
  have endPair := Finset.card_insert_le (M.length-1) ({M.length} : Finset Nat)
  simp only [Finset.card_singleton] at endPair
  omega

private theorem far_endpoints (M : Shortest G f 3) {z : Fin n}
    (outside : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (i j : Fin (M.length+1)) (gap : i.val+3 ≤ j.val)
    (ei : G.adj z (labels M i)=true) (ej : G.adj z (labels M j)=true) :
    i.val=0 ∧ j.val=M.length := by
  have fit := j.isLt
  by_contra! h
  exact spaced M i j gap (by omega) outside fresh ((G.symm _ _).trans ei) ej

theorem off_charge (M : Shortest G f 3) (long : 11 ≤ M.length) {z : Fin n}
    (outside : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (row G (pathSet M) z).card+(if 0 < (attachments G f z).card then 1 else 0) ≤ 3 := by
  classical
  let L := labels M
  rw [pathSet,by_image]
  let S := (Finset.univ : Finset (Fin (M.length+1))).filter (fun i=>G.adj z (L i)=true)
  change S.card+(if 0 < (attachments G f z).card then 1 else 0) ≤ 3
  have adjacent (i : Fin (M.length+1)) (hi : i∈S) : G.adj z (L i)=true :=
    (Finset.mem_filter.mp hi).2
  have pair (a b : Nat) (all : ∀ i∈S,i.val=a ∨ i.val=b) : S.card ≤ 2 := by
    have sub : S.image Fin.val⊆({a,b} : Finset Nat) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      simpa using all i hi
    have cap := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at cap
    exact cap.trans ((Finset.card_insert_le _ _).trans (by simp))
  by_cases separated : ∃ i∈S,∃ j∈S,i.val+3 ≤ j.val
  · obtain ⟨i,hi,j,hj,dist⟩ := separated
    obtain ⟨left,right⟩ := far_endpoints M outside fresh i j dist (adjacent _ hi) (adjacent _ hj)
    have onlyEnd : S.card ≤ 2 := pair 0 M.length (by
      intro t ht
      by_contra! inner
      by_cases later : i.val+3 ≤ t.val
      · exact inner.2 (far_endpoints M outside fresh i t later (adjacent _ hi) (adjacent _ ht)).2
      exact inner.1 (far_endpoints M outside fresh t j (by omega) (adjacent _ ht) (adjacent _ hj)).1)
    split <;> omega
  push Not at separated
  by_cases live : 0 < (attachments G f z).card
  · rw [ite_eq_left live]
    have allowed (i : Fin (M.length+1)) (hi : i∈S) :
        i.val=0 ∨ i.val=1 ∨ i.val=M.length-1 ∨ i.val=M.length := by
      obtain ⟨b,mem⟩ := Finset.card_pos.mp live
      have touch := attached mem
      have edge := adjacent i hi
      have top := i.isLt
      by_contra! inner
      by_cases same : b=M.route.a
      · exact no_late_attachment M i (by omega) (by omega) z outside fresh edge b M.route.b touch
          M.route.last (same.symm ▸ M.route.distinct)
      exact no_early_attachment M i (by omega) (by omega) z outside fresh
        ((G.symm _ _).trans edge) M.route.a b M.route.first touch (Ne.symm same)
    by_cases left : ∃ i∈S,i.val ≤ 1
    · obtain ⟨j,hj,low⟩ := left
      exact Nat.add_le_add_right (pair 0 1 (by
        intro i hi
        have spread := separated j hj i hi
        rcases allowed i hi with h|h|h|h <;> omega)) _
    push Not at left
    exact Nat.add_le_add_right (pair (M.length-1) M.length (by
      intro i hi
      rcases allowed i hi with h|h|h|h
      · exact False.elim (by have := left i hi;omega)
      · exact False.elim (by have := left i hi;omega)
      · exact Or.inl h
      exact Or.inr h)) _
  rw [ite_eq_right live,Nat.add_zero]
  exact C13CliqueEdgeLedger.narrow S (by
    intro i hi j hj
    have := separated j hj i hi
    omega)

#print axioms path_edges
#print axioms attached_on_path
#print axioms off_charge
end Erdos556External.C13CliqueNineLongRows
