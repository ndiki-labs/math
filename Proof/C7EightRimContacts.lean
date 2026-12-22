module
import all C7ThirteenAfterTen
import all C13PathsOnDisjointSets
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Contact restrictions for a longest eight-rim. The finite certificates
refer to positions on the rim and the length of one actual outside path. -/
namespace Erdos556External.C7EightRimContacts

open RamseyC9 ExteriorBlockReduction
open SimpleGraph (Walk)
open C13PathsOnDisjointSets (On connect)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev inside (i : Fin 8) : Fin 13 := Fin.castLEEmb (by decide) i

def outside (i : Fin 5) : Fin 13 := ⟨8+i.val,by have := i.isLt;omega⟩

theorem inside_outside (a : Fin 8) (u : Fin 5) : inside a≠outside u := by
  intro eq
  have equal := congrArg Fin.val eq
  change a.val=8+u.val at equal
  omega

theorem outside_injective : Function.Injective outside := by
  intro a b same
  have t := congrArg Fin.val same
  change 8+a.val=8+b.val at t
  exact Fin.ext (by omega)

def core (G : Graph 13) := G.induced inside

def exterior (G : Graph 13) : SimpleGraph (Fin 5) where
  Adj u v := G.Adj (outside u) (outside v)
  symm := ⟨fun {_ _} h=>G.symmetric h⟩
  loopless := ⟨fun u=>G.loopless (outside u)⟩

noncomputable def contacts (G : Graph 13) (u : Fin 5) : Finset (Fin 8) :=
  Finset.univ.filter (fun a=>G.Adj (inside a) (outside u))

theorem attach (G : Graph 13) (u : Fin 5) (a : Fin 8) :
    a∈contacts G u ↔ G.Adj (inside a) (outside u) := by simp [contacts]

private theorem apart : Disjoint (Set.range inside) (Set.range outside) :=
  Set.disjoint_left.mpr (fun _ ⟨a,ha⟩ ⟨u,hu⟩=>inside_outside a u (ha.trans hu.symm))

def lift (G : Graph 13) {u v : Fin 5} (P : (exterior G).Walk u v) (simple : P.IsPath) :
    On G P.length (outside u) (outside v) (Set.range outside) := by
  let q (i : Fin (P.length+1)) := outside (P.getVert i.val)
  refine ⟨⟨q,?_,congrArg outside P.getVert_zero,congrArg outside P.getVert_length,
    fun i=>P.adj_getVert_succ i.isLt⟩,fun i=>⟨P.getVert i.val,rfl⟩⟩
  intro i j eq
  exact Fin.ext (simple.getVert_injOn (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt) (outside_injective eq))

def Compatible (k : Fin 5) (a b : Fin 8) : Prop :=
  ∀ d : Fin 8, (cycleStep a d.val=b ∨ cycleStep b d.val=a) →
    k.val+d.val+2<9 ∧ k.val+d.val+2≠7

instance (k : Fin 5) (a b : Fin 8) : Decidable (Compatible k a b) := by
  unfold Compatible
  infer_instance

private def path_range {G : Graph 13} (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (a d : Fin 8) : On G d.val (inside a) (inside (cycleStep a d.val)) (Set.range inside) := by
  have injective : Function.Injective inside := (Fin.castLEEmb (by decide : 8≤13)).injective
  let P := G.path_along_cycle (l:=d.val) inside injective ham a d.isLt
  exact ⟨P,fun i=>⟨cycleStep a i.val,rfl⟩⟩

private theorem one_direction {G : Graph 13} (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9) {u v : Fin 5}
    {k : Nat} (Q : On G k (outside u) (outside v) (Set.range outside))
    {a b : Fin 8} (ha : a∈contacts G u) (hb : b∈contacts G v)
    (d : Fin 8) (on : cycleStep a d.val=b) : k+d.val+2<9 ∧ k+d.val+2≠7 := by
  subst b
  let P := path_range ham a d
  have e : G.Adj (outside v) (inside (cycleStep a d.val)) := G.symmetric ((attach G v _).mp hb)
  let back : On G d.val (inside (cycleStep a d.val)) (inside a) (Set.range inside) :=
    ⟨P.path.reverse,fun i=>by simpa only [Graph.SimplePath.reverse] using P.contained i.rev⟩
  let R := connect Q back apart.symm e
  have exactCycle : ContainsExact G (k+1+d.val+1) :=
    ⟨R.path.vertex,R.path.injective,G.cycle_embedding_of_closed_path R.path ((attach G u a).mp ha)⟩
  constructor
  · by_contra! big
    exact long ⟨k+1+d.val+1,by omega,exactCycle⟩
  intro eq
  apply absent
  rw [show 7=k+1+d.val+1 from by omega]
  exact exactCycle

theorem compatible {G : Graph 13} (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9) {u v : Fin 5}
    {k : Fin 5} (P : On G k.val (outside u) (outside v) (Set.range outside))
    {a b : Fin 8} (ha : a∈contacts G u) (hb : b∈contacts G v) : Compatible k a b := by
  intro d oriented
  rcases oriented with h|h
  · exact one_direction ham absent long P ha hb d h
  let Q : On G k.val (outside v) (outside u) (Set.range outside) :=
    ⟨P.path.reverse,fun i=>by simpa only [Graph.SimplePath.reverse] using P.contained i.rev⟩
  exact one_direction ham absent long Q hb ha d h

private def wide (L : List (Fin 8)) : Bool :=
  L.any (fun a=>L.any (fun b=>!decide (Compatible 0 a b)))

private theorem five_blocked : ((List.finRange 8).sublistsLen 5).all wide=true := by decide +kernel

theorem cap (G : Graph 13) (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9) (u : Fin 5) :
    (contacts G u).card≤4 := by
  classical
  by_contra! big
  obtain ⟨S,subset,size⟩ := Finset.exists_subset_card_eq (show 5≤(contacts G u).card by omega)
  let L := (List.finRange 8).filter fun t=>decide (t∈S)
  have eq : L.toFinset=S := by ext i;simp [L]
  have length : L.length=5 := by
    rw [←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)),eq,size]
  have cover := List.all_eq_true.mp five_blocked L (List.mem_sublistsLen.mpr ⟨List.filter_sublist,length⟩)
  obtain ⟨a,ha,more⟩ := List.any_eq_true.mp cover
  obtain ⟨b,hb,none⟩ := List.any_eq_true.mp more
  have point (t : Fin 8) (ht : t∈L) : t∈contacts G u := subset (eq ▸ List.mem_toFinset.mpr ht)
  let P : On G 0 (outside u) (outside u) (Set.range outside) :=
    ⟨Graph.SimplePath.single G _,fun _=>⟨u,rfl⟩⟩
  have h := compatible ham absent long (k:=0) P (point a ha) (point b hb)
  simp [h] at none

private theorem one_set : ∀ (k : Fin 5) (b : Fin 8),0<k.val →
    ((Finset.univ : Finset (Fin 8)).filter (fun a=>Compatible k a b)).card≤3 := by decide +kernel

private theorem two_sets : ∀ (k : Fin 5) (b c : Fin 8),0<k.val → b≠c →
    ((Finset.univ : Finset (Fin 8)).filter (fun a=>Compatible k a b ∧ Compatible k a c)).card≤2 :=
  by decide +kernel

theorem long_coincides : ∀ (k : Fin 5) (a b : Fin 8),3≤k.val → Compatible k a b → a=b :=
  by decide +kernel

theorem pair_cap (G : Graph 13) (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9) {u v : Fin 5}
    {k : Fin 5} (positive : 0<k.val)
    (P : On G k.val (outside u) (outside v) (Set.range outside)) :
    (contacts G u).card+(contacts G v).card≤4 := by
  classical
  have capU := cap G ham absent long u
  have capV := cap G ham absent long v
  by_contra! excess
  have any (x : Fin 5) (h : 0<(contacts G x).card) : (contacts G x).Nonempty := Finset.card_pos.mp h
  obtain ⟨b,hb⟩ := any v (by omega)
  have uThree := (Finset.card_le_card (t:=Finset.univ.filter (fun a=>Compatible k a b))
    (fun a ha=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,compatible ham absent long P ha hb⟩)).trans
    (one_set k b positive)
  let Q : On G k.val (outside v) (outside u) (Set.range outside) :=
    ⟨P.path.reverse,fun i=>by simpa only [Graph.SimplePath.reverse] using P.contained i.rev⟩
  obtain ⟨a,ha⟩ := any u (by omega)
  have vThree := (Finset.card_le_card (t:=Finset.univ.filter (fun b=>Compatible k b a))
    (fun b hb=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,compatible ham absent long Q hb ha⟩)).trans
    (one_set k a positive)
  obtain ⟨c,hc,cb⟩ := Finset.exists_mem_ne (s:=contacts G v) (a:=b) (by omega)
  have uTwo := (Finset.card_le_card (t:=Finset.univ.filter
    (fun a=>Compatible k a b ∧ Compatible k a c))
    (fun a ha=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      compatible ham absent long P ha hb,compatible ham absent long P ha hc⟩)).trans
    (two_sets k b c positive cb.symm)
  obtain ⟨a',ha',a'a⟩ := Finset.exists_mem_ne (s:=contacts G u) (a:=a) (by omega)
  have vTwo := (Finset.card_le_card (t:=Finset.univ.filter
    (fun b=>Compatible k b a ∧ Compatible k b a'))
    (fun b hb=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      compatible ham absent long Q hb ha,compatible ham absent long Q hb ha'⟩)).trans
    (two_sets k a a' positive a'a.symm)
  omega

#print axioms pair_cap
end Erdos556External.C7EightRimContacts
