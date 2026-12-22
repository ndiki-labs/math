module
import all C32SparseFanScore
import all CroppedUnorderedGapBudget
import all Odd35LocalRoute

namespace Erdos556External.C22FourLineCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private def Added (i j : Fin 5) : Option (Fin 5)→Option (Fin 5)→Prop
  | some a,some b => a≠b
  | some a,none | none,some a => a=i ∨ a=j
  | none,none => False

private instance (i j : Fin 5) (a b : Option (Fin 5)) : Decidable (Added i j a b) := by
  cases a <;> cases b <;> unfold Added <;> infer_instance

private def routes : List (List (Option (Fin 5))) := [
  [some 0, none, some 1, some 2, some 3, some 4],
  [some 0, none, some 2, some 1, some 3, some 4],
  [some 0, none, some 3, some 1, some 2, some 4],
  [some 0, some 1, none, some 2, some 3, some 4],
  [some 0, some 1, none, some 3, some 2, some 4],
  [some 0, some 2, some 3, some 1, none, some 4],
  [some 0, some 1, some 2, none, some 3, some 4],
  [some 0, some 1, some 3, some 2, none, some 4],
  [some 0, some 1, some 2, some 3, none, some 4]
]

private theorem clip {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (complete : ∀ i j,i≠j→G.Adj (Q.vertex i) (Q.vertex j))
    (i j : Fin 5) (ordered : i<j) (notEnds : ¬(i=0 ∧ j=4))
    (z : Exterior P Q apart) (left : G.Adj (Q.vertex i) z.val.val)
    (right : G.Adj (Q.vertex j) z.val.val) : OutsideExtension P Q := by
  have audit : ∀ i j : Fin 5,i<j → ¬(i=0 ∧ j=4) → ∃ L∈routes,
      Odd35LocalRoute.Detour (q:=4) (some 0) (some 4) L (Added i j) := by decide +kernel
  obtain ⟨L,_,certificate⟩ := audit i j ordered notEnds
  let label (a : Option (Fin 5)) := a.elim z.val.val Q.vertex
  have once : Function.Injective label := by
    intro a b equal
    cases a <;> cases b
    · rfl
    · exact (z.property _ (Subtype.ext equal.symm)).elim
    · exact (z.property _ (Subtype.ext equal)).elim
    exact congrArg some (Q.injective equal)
  have safe (a : Fin (p+1)) (b : Option (Fin 5)) : P.vertex a≠label b := by
    cases b
    · exact z.val.property a
    exact apart a _
  refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl L
    (Added i j) certificate ?_
  intro a b edge
  cases a <;> cases b
  · exact edge.elim
  · rcases edge with rfl|rfl
    · exact left.symm
    exact right.symm
  · rcases edge with rfl|rfl
    · exact left
    exact right
  exact complete _ _ edge

private theorem without_one {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j : Fin 5) (different : i≠j) (missing : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)≤3 := by
  classical
  let N : Finset (Fin 5) := Finset.univ.filter (fun k=>G.Adj (Q.vertex i) (Q.vertex k))
  have cap : N⊆Finset.univ \ ({i,j} : Finset (Fin 5)) := by
    intro k member
    have e := (Finset.mem_filter.mp member).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro mem
    rcases Finset.mem_insert.mp mem with rfl|eq
    · exact G.irrefl e
    have same := Finset.mem_singleton.mp eq
    subst k
    exact missing e
  have bound := Finset.card_le_card cap
  have cardN : N.card=contacts Q (Q.vertex i) := by
    exact (Fintype.card_of_subtype N (fun k=>Finset.mem_filter.trans (by simp))).symm
  rw [cardN,Finset.card_sdiff_of_subset (Finset.subset_univ _)] at bound
  simpa [different] using bound

/- A surviving chord forbids at least one of the six nonconsecutive pairs.
For 1–3 insert at 0–2, and for 2–4 insert at 1–3. -/
private theorem chord_clip {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (z : Exterior P Q apart) (i j : Fin 5)
    (left : G.Adj (Q.vertex i) z.val.val) (right : G.Adj (Q.vertex j) z.val.val)
    (chords : (i=0 ∧ j=2 ∧ G.Adj (Q.vertex 1) (Q.vertex 3)) ∨
      (i=1 ∧ j=3 ∧ G.Adj (Q.vertex 2) (Q.vertex 4))) : OutsideExtension P Q := by
  let label (a : Option (Fin 5)) := a.elim z.val.val Q.vertex
  have once : Function.Injective label := by
    intro a b equal
    cases a <;> cases b
    · rfl
    · exact (z.property _ (Subtype.ext equal.symm)).elim
    · exact (z.property _ (Subtype.ext equal)).elim
    exact congrArg some (Q.injective equal)
  have safe (a : Fin (p+1)) (b : Option (Fin 5)) : P.vertex a≠label b := by
    cases b
    · exact z.val.property a
    exact apart a _
  let edge := fun x y => G.Adj (label x) (label y)
  rcases chords with ⟨rfl,rfl,chord⟩|⟨rfl,rfl,chord⟩
  · refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,none,some 2,some 1,some 3,some 4] edge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro k
    change Fin 5 at k
    fin_cases k
    · exact left
    · exact right.symm
    · exact (Q.step 1).symm
    · exact chord
    exact Q.step 3
  refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
    [some 0,some 1,none,some 3,some 2,some 4] edge ?_ (fun _ _ h=>h)
  refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
  intro k
  change Fin 5 at k
  fin_cases k
  · exact Q.step 0
  · exact left
  · exact right.symm
  · exact (Q.step 2).symm
  exact chord

set_option maxHeartbeats 1200000 in
theorem impossible {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (stock : 20≤δ+surplus)
    (long : 14≤p) (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P)
    (detour : ¬OutsideExtension P Q)
    (noRepeat : ∀ i j : Fin 5,i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) :
    False := by
  classical
  let q := 4
  let Z := Exterior P Q apart
  let u (i : Fin (q+1)) := contacts P (Q.vertex i)
  let v (i : Fin (q+1)) := contacts Q (Q.vertex i)
  let line (i : Fin 5) (z : Z) := G.Adj (Q.vertex i) z.val.val
  let deg (i : Fin 5) := Fintype.card {z : Z // line i z}
  let broad (ij : Fin 5×Fin 5) := decide (ij.1.val + 1 < ij.2.val)
  let narrow (ij : Fin 5×Fin 5) := decide (ij.1=0 ∧ ij.2=4)
  have wide (i j : Fin 5) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
      broad (i,j)=true := by
    change decide (i.val + 1 < j.val)=true
    apply decide_eq_true
    by_contra! adjacent
    change i.val < j.val at before
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
        (liftOutside P Q apart) z.val z.property i j (by omega) first.symm second.symm)
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have onP := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ same=>same)
  change (∑ i : Fin 5,u i)+(p+q+1)/6≤p+q+1 at onP
  have saving : 3≤(p+q+1)/6 := by dsimp [q];omega
  have onQ : (∑ i : Fin 5,v i)≤5*q := by
    have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i)
    simpa [q,v] using total
  have one (i : Fin 5) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  by_cases complete : ∀ i j : Fin 5,i≠j → G.Adj (Q.vertex i) (Q.vertex j)
  · have tight (i j : Fin 5) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
        narrow (i,j)=true := by
      change decide (i=0 ∧ j=4)=true
      exact decide_eq_true (Classical.byContradiction fun notEnds=>
        detour (clip G P Q apart complete i j before notEnds z first second))
    have outer := C32SparseFanScore.score (by decide) line narrow tight noRepeat
    have cardKeep : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ narrow a=true}=1 := by decide +kernel
    rw [cardKeep] at outer
    change (∑ i,deg i)≤Fintype.card Z+1 at outer
    dsimp [q] at *
    omega
  push Not at complete
  obtain ⟨i,j,ne,missing⟩ := complete
  have fewer (k : Fin 5) : v k≤4 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q k
  have fewerI : v i≤3 := without_one G Q i j ne missing
  have fewerJ : v j≤3 := without_one G Q j i ne.symm (fun e=>missing e.symm)
  have smallQ : (∑ i : Fin 5,v i)≤18 := by
    let two : Finset (Fin 5) := {i,j}
    let consume (k : Fin 5) : Nat := if k∈two then 0 else 1
    have each (k : Fin 5) : v k≤3+consume k := by
      by_cases hit : k∈two
      · rcases Finset.mem_insert.mp hit with rfl|atJ
        · simpa [consume,hit] using fewerI
        have eq := Finset.mem_singleton.mp atJ
        subst k
        simpa [consume,hit] using fewerJ
      simpa [consume,hit] using fewer k
    have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun k _=>each k)
    rw [Finset.sum_add_distrib] at total
    have constant : (∑ _ : Fin 5, (3 : Nat))=15 := by decide +kernel
    rw [constant] at total
    have cap : (∑ k : Fin 5,consume k)=3 := by
      simp only [consume,Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const,smul_eq_mul,mul_one]
      have equality : (Finset.univ.filter fun k=>k∉two)=(Finset.univ \ two) := by
        ext k
        simp
      rw [equality,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [two,ne]
    omega
  by_cases chord13 : G.Adj (Q.vertex 1) (Q.vertex 3)
  · let keep02 (a : Fin 5×Fin 5) := broad a && !(decide (a.1=0 ∧ a.2=2))
    have tight (x y : Fin 5) (before : x<y) (z : Z) (first : line x z) (second : line y z) :
        keep02 (x,y)=true := by
      have excluded : ¬(x=0 ∧ y=2) := fun eq=>detour
        (chord_clip G P Q apart z x y first second (.inl ⟨eq.1,eq.2,chord13⟩))
      apply Bool.and_eq_true_iff.mpr
      refine ⟨wide x y before z first second,?_⟩
      change (!decide (x=0 ∧ y=2))=true
      rw [decide_eq_false excluded] <;> decide
    have outer := C32SparseFanScore.score (by decide) line keep02 tight noRepeat
    have cardKeep : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ keep02 a=true}=5 := by decide +kernel
    rw [cardKeep] at outer
    change (∑ i,deg i)≤Fintype.card Z+5 at outer
    dsimp [q] at *
    omega
  by_cases chord24 : G.Adj (Q.vertex 2) (Q.vertex 4)
  · let keep13 (a : Fin 5×Fin 5) := broad a && !(decide (a.1=1 ∧ a.2=3))
    have tight (x y : Fin 5) (before : x<y) (z : Z) (first : line x z) (second : line y z) :
        keep13 (x,y)=true := by
      have excluded : ¬(x=1 ∧ y=3) := fun eq=>detour
        (chord_clip G P Q apart z x y first second (.inr ⟨eq.1,eq.2,chord24⟩))
      apply Bool.and_eq_true_iff.mpr
      refine ⟨wide x y before z first second,?_⟩
      change (!decide (x=1 ∧ y=3))=true
      rw [decide_eq_false excluded] <;> decide
    have outer := C32SparseFanScore.score (by decide) line keep13 tight noRepeat
    have cardKeep : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ keep13 a=true}=5 := by decide +kernel
    rw [cardKeep] at outer
    change (∑ i,deg i)≤Fintype.card Z+5 at outer
    dsimp [q] at *
    omega
  have boundedQ : (∑ i : Fin 5,v i)≤16 := by
    have a := fewer 0
    have b : v 1≤3 := without_one G Q 1 3 (by decide) chord13
    have c : v 2≤3 := without_one G Q 2 4 (by decide) chord24
    have d : v 3≤3 := without_one G Q 3 1 (by decide) (fun e=>chord13 e.symm)
    have e : v 4≤3 := without_one G Q 4 2 (by decide) (fun e=>chord24 e.symm)
    have five : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide +kernel
    rw [five,Finset.sum_insert (by decide : (0 : Fin 5)∉({1,2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5)∉({2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5)∉({3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5)∉({4} : Finset (Fin 5))),Finset.sum_singleton]
    omega
  have outer := C32SparseFanScore.score (by decide) line broad wide noRepeat
  have cardKeep : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ broad a=true}=6 := by decide +kernel
  rw [cardKeep] at outer
  change (∑ i,deg i)≤Fintype.card Z+6 at outer
  dsimp [q] at *
  omega

#print axioms impossible
end Erdos556External.C22FourLineCharge
