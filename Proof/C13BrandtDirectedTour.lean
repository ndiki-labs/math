module
import all C12SpokeNormalization
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! Christian Hissibini, private. A directed complete graph with at
most two fewer missing arcs than vertices has a spanning tour. This
is the insertion step for the endpoint-prescribed bipartite path in
the bipartite deletion case of Brandt's induction. -/
namespace Erdos556External.C13BrandtDirectedTour

open C12SpokeNormalization (idx idx_bijection)
set_option autoImplicit false
set_option maxRecDepth 16384

def missing {V : Type} [DecidableEq V] (edge : V→V→Bool) (S : Finset V) : Finset (V×V) :=
  (S ×ˢ S).filter (fun ab=>ab.1≠ab.2 ∧ edge ab.1 ab.2=false)

structure Tour {V : Type} [DecidableEq V] (edge : V→V→Bool) (S : Finset V) where
  size : Nat
  order_eq : size=S.card
  label : Fin size ↪ V
  covers : Set.range label=(S : Set V)
  links : ∀ i,edge (label i) (label (Erdos556.next i))=true

private theorem succ_injective (m : Nat) : Function.Injective (Erdos556.next : Fin m→Fin m) := by
  intro i j same
  have h := congrArg Fin.val same
  change (i.val+1)%m=(j.val+1)%m at h
  apply Fin.ext
  have iBound := i.isLt
  have jBound := j.isLt
  by_cases first : i.val+1<m
  · rw [Nat.mod_eq_of_lt first] at h
    by_cases second : j.val+1<m
    · rw [Nat.mod_eq_of_lt second] at h
      omega
    rw [show j.val+1=m by omega,Nat.mod_self] at h
    omega
  rw [show i.val+1=m by omega,Nat.mod_self] at h
  by_cases second : j.val+1<m
  · rw [Nat.mod_eq_of_lt second] at h
    omega
  omega

private theorem succ_ne {m : Nat} (size : 2≤m) (i : Fin m) : Erdos556.next i≠i := by
  intro eq
  have h := congrArg Fin.val eq
  change (i.val+1)%m=i.val at h
  have bound := i.isLt
  by_cases inner : i.val+1<m
  · rw [Nat.mod_eq_of_lt inner] at h
    omega
  rw [show i.val+1=m by omega,Nat.mod_self] at h
  omega

private theorem first_index {m : Nat} (positive : 0<m) (i : Fin m) :
    idx i ⟨0,positive⟩=i := by
  apply Fin.ext
  change (i.val+0)%m=i.val
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem last_index {m : Nat} (positive : 0<m) (i : Fin m) :
    idx (Erdos556.next i) ⟨m-1,by omega⟩=i := by
  apply Fin.ext
  change ((i.val+1)%m+(m-1))%m=i.val
  rw [Nat.mod_add_mod,show i.val+1+(m-1)=i.val+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

private theorem step_index {m : Nat} (i a b : Fin m) (step : b.val=a.val+1) :
    idx i b=Erdos556.next (idx i a) := by
  apply Fin.ext
  change (i.val+b.val)%m=((i.val+a.val)%m+1)%m
  rw [Nat.mod_add_mod,step,Nat.add_assoc]

private theorem complete_tour {V : Type} [DecidableEq V] (edge : V→V→Bool) (S : Finset V)
    (room : 2≤S.card) (complete : missing edge S=∅) : Nonempty (Tour edge S) := by
  classical
  have count : Fintype.card (↥(S : Set V))=S.card := Fintype.card_coe S
  let e : Fin S.card ≃ ↥(S : Set V) :=
    (finCongr count.symm).trans (Fintype.equivFin (↥(S : Set V))).symm
  let label : Fin S.card ↪ V := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨⟨S.card,rfl,label,?_,?_⟩⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  intro i
  by_contra no
  have miss : (label i,label (Erdos556.next i))∈missing edge S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨(e i).property,(e (Erdos556.next i)).property⟩,
      fun eq=>succ_ne room i (label.injective eq).symm,Bool.eq_false_of_ne_true no⟩
  rw [complete] at miss
  exact Finset.notMem_empty _ miss

private theorem insert_tour {V : Type} [DecidableEq V] (edge : V→V→Bool) (S : Finset V)
    (a : V) (inS : a∈S) (small : (missing edge S).card+2≤S.card)
    (T : Tour edge (S.erase a)) (sameRoom : 2≤(S.erase a).card) : Nonempty (Tour edge S) := by
  classical
  let m := T.size
  have positive : 0<m := by have := T.order_eq; omega
  have size : m+1=S.card := by
    dsimp [m]
    rw [T.order_eq]
    exact Finset.card_erase_add_one inS
  have live (i : Fin m) : T.label i∈S ∧ T.label i≠a := by
    have here : T.label i∈S.erase a := by
      have h : T.label i∈Set.range T.label := ⟨i,rfl⟩
      rwa [T.covers] at h
    obtain ⟨outside,here⟩ := Finset.mem_erase.mp here
    exact ⟨here,outside⟩
  have slot : ∃ i : Fin m,edge (T.label i) a=true ∧ edge a (T.label (Erdos556.next i))=true := by
    by_contra! no
    let witness (i : Fin m) :=
      if edge (T.label i) a then (a,T.label (Erdos556.next i)) else (T.label i,a)
    have absent (i : Fin m) : witness i∈missing edge S := by
      have here := live i
      have after := live (Erdos556.next i)
      by_cases can : edge (T.label i) a=true
      · simp only [witness,ite_eq_left can]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨inS,after.1⟩,
          after.2.symm,Bool.eq_false_of_ne_true (no i can)⟩
      simp only [witness,ite_eq_right can]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨here.1,inS⟩,
        here.2,Bool.eq_false_of_ne_true can⟩
    have inj : Function.Injective witness := by
      intro i j eq
      by_cases fi : edge (T.label i) a=true <;> by_cases fj : edge (T.label j) a=true
      · exact succ_injective m (T.label.injective (congrArg Prod.snd (by simpa only [witness,fi,fj,if_true] using eq)))
      · have conflict := congrArg Prod.fst eq
        simp only [witness,ite_eq_left fi,ite_eq_right fj] at conflict
        exact ((live j).2 conflict.symm).elim
      · have conflict := congrArg Prod.fst eq
        simp only [witness,ite_eq_right fi,ite_eq_left fj] at conflict
        exact ((live i).2 conflict).elim
      have equal := congrArg Prod.fst eq
      simp only [witness,ite_eq_right fi,ite_eq_right fj] at equal
      exact T.label.injective equal
    have fits : (Finset.univ.map (⟨witness,inj⟩ : Fin m ↪ (V×V))).card≤(missing edge S).card :=
      Finset.card_le_card (by
        intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
        exact absent i)
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at fits
    omega
  obtain ⟨term,inTerm,outTerm⟩ := slot
  let rotate : Fin m ↪ Fin m := ⟨idx (Erdos556.next term),(idx_bijection _).1⟩
  let rotated := rotate.trans T.label
  let word (i : Fin (m+1)) : V :=
    if zero : i.val=0 then a else rotated ⟨i.val-1,by have := i.isLt; omega⟩
  have before (i : Fin (m+1)) (zero : i.val=0) : word i=a := dite_eq_left zero
  have starts : word ⟨0,by omega⟩=a := before _ rfl
  have after (i : Fin (m+1)) (nz : i.val≠0) :
      word i=rotated ⟨i.val-1,by have := i.isLt;omega⟩ := dite_eq_right nz
  have distinct : Function.Injective word := by
    intro i j same
    by_cases iz : i.val=0 <;> by_cases jz : j.val=0
    · exact Fin.ext (iz.trans jz.symm)
    · rw [before i iz,after j jz] at same
      exact ((live _).2 same.symm).elim
    · rw [after i iz,before j jz] at same
      exact ((live _).2 same).elim
    rw [after i iz,after j jz] at same
    have equal := congrArg Fin.val (rotated.injective same)
    change i.val-1=j.val-1 at equal
    exact Fin.ext (by omega)
  refine ⟨⟨m+1,size,⟨word,distinct⟩,?_,?_⟩⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      change word i∈S
      by_cases zero : i.val=0
      · exact (before i zero).symm ▸ inS
      rw [after i zero]
      exact (live _).1
    intro on
    by_cases eq : x=a
    · exact ⟨⟨0,by omega⟩,starts.trans eq.symm⟩
    have hx : x∈Set.range T.label := by
      rw [T.covers]
      exact Finset.mem_erase.mpr ⟨eq,on⟩
    obtain ⟨j,rfl⟩ := hx
    obtain ⟨u,eq⟩ := (idx_bijection (Erdos556.next term)).2 j
    refine ⟨⟨u.val+1,by have := u.isLt;omega⟩,?_⟩
    simp [word,rotated,rotate,eq]
  intro i
  change edge (word i) (word (Erdos556.next i))=true
  let j := Erdos556.next i
  have jNext : j.val=(i.val+1)%(m+1) := rfl
  have iRoom := i.isLt
  by_cases zero : i.val=0
  · have nextOne : j.val=1 := by rw [jNext,zero];exact Nat.mod_eq_of_lt (by omega)
    rw [before i zero,after j (by omega)]
    change edge a (T.label (idx (Erdos556.next term) ⟨j.val-1,by omega⟩))=true
    rw [show (⟨j.val-1,by omega⟩ : Fin m)=⟨0,positive⟩ from Fin.ext (by change j.val-1=0;omega),
        first_index positive]
    exact outTerm
  by_cases wrap : i.val+1=m+1
  · have jZero : j.val=0 := by rw [jNext,wrap,Nat.mod_self]
    rw [after i zero,before j jZero]
    change edge (T.label (idx (Erdos556.next term) ⟨i.val-1,by omega⟩)) a=true
    rw [show (⟨i.val-1,by omega⟩ : Fin m)=⟨m-1,by omega⟩ from Fin.ext (by change i.val-1=m-1;omega),
        last_index positive]
    exact inTerm
  have nextStep : j.val=i.val+1 := by rw [jNext,Nat.mod_eq_of_lt (by omega)]
  rw [after i zero,after j (by omega)]
  change edge (T.label (idx (Erdos556.next term) ⟨i.val-1,by omega⟩))
    (T.label (idx (Erdos556.next term) ⟨j.val-1,by have := j.isLt;omega⟩))=true
  have advance := step_index (Erdos556.next term)
    ⟨i.val-1,by omega⟩ ⟨j.val-1,by have := j.isLt;omega⟩ (by change j.val-1=i.val-1+1;omega)
  rw [advance]
  exact T.links _

theorem spanning {V : Type} [DecidableEq V] (edge : V→V→Bool) (S : Finset V)
    (small : (missing edge S).card+2≤S.card) : Nonempty (Tour edge S) := by
  classical
  by_cases none : missing edge S=∅
  · exact complete_tour edge S (by omega) none
  obtain ⟨⟨a,b⟩,bad⟩ := Finset.nonempty_iff_ne_empty.mpr none
  have inh := Finset.mem_filter.mp bad
  have inS : a∈S := (Finset.mem_product.mp inh.1).1
  have upper : (missing edge (S.erase a)).card<(missing edge S).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro xy h
      obtain ⟨within,rest⟩ := Finset.mem_filter.mp h
      obtain ⟨one,two⟩ := Finset.mem_product.mp within
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_of_mem_erase one,Finset.mem_of_mem_erase two⟩,rest⟩
    intro eq
    rw [←eq] at bad
    exact (Finset.notMem_erase a S) (Finset.mem_product.mp (Finset.mem_filter.mp bad).1).1
  have count : (S.erase a).card+1=S.card := Finset.card_erase_add_one inS
  have enough : (missing edge (S.erase a)).card+2≤(S.erase a).card := by omega
  obtain ⟨old⟩ := spanning edge (S.erase a) enough
  exact insert_tour edge S a inS small old (by omega)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem inS

#print axioms spanning
end Erdos556External.C13BrandtDirectedTour
