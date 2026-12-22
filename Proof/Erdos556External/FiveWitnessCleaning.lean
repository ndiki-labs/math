module
import all Erdos556External.CanonicalWitnessCleaning

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-NOYAUX-7M-4, five witnesses and two anchor budgets.
Choose five actual simple witnesses and retain an extra clean vertex
on one side, without replacing the actual cut by a smaller arbitrary view.
WIP, not admitted.
-/
namespace Erdos556External.FiveWitnessCleaning
open Erdos556 BipartiteLayerTransport SaturatedExterior ActualAnchorBudget
open CanonicalWitnessCleaning DistinctRepresentatives
set_option autoImplicit false

private theorem pick_five {N : Nat} (xs : List (Fin N)) (distinct : xs.Nodup) (room : 5≤xs.length) :
    ∃ W : Fin 5 → Fin N,Function.Injective W ∧ ∀ i,W i∈xs := by
  let W := fun i : Fin 5 => xs[i.val]'(by have := i.isLt;omega)
  refine ⟨W,?_,fun i => List.getElem_mem _⟩
  intro i j equal
  exact Fin.ext (distinct.eq_of_getElem_eq _ _ equal)

private theorem five_avoid_one_anchor {N : Nat}
    (Z : List (Fin N)) (distinct : Z.Nodup) (nine : 9≤Z.length)
    (colour : EdgeColouring N) (blue : Fin 3) (a b : Fin N)
    (notBoth : ∀ w∈Z,colour w a=blue → colour w b=blue → False) :
    ∃ (anchor : Fin N) (W : Fin 5 → Fin N),
      (anchor=a ∨ anchor=b) ∧ Function.Injective W ∧
      (∀ i,W i∈Z) ∧ ∀ i,colour (W i) anchor≠blue := by
  classical
  let first := Z.filter (fun w => decide (colour w a≠blue))
  let second := Z.filter (fun w => decide (colour w b≠blue))
  have cover : Z⊆first++second := by
    intro w wIn
    by_cases noA : colour w a≠blue
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨wIn,decide_eq_true noA⟩)
    · have atA : colour w a=blue := Classical.byContradiction noA
      have noB : colour w b≠blue := fun atB => notBoth w wIn atA atB
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨wIn,decide_eq_true noB⟩)
  have count := distinct.length_le_of_subset cover
  simp only [List.length_append] at count
  by_cases roomA : 5≤first.length
  · obtain ⟨W,wDistinct,inside⟩ := pick_five first (distinct.filter _) roomA
    exact ⟨a,W,Or.inl rfl,wDistinct,fun i => (List.mem_filter.mp (inside i)).1,
      fun i => of_decide_eq_true (List.mem_filter.mp (inside i)).2⟩
  · have roomB : 5≤second.length := by omega
    obtain ⟨W,wDistinct,inside⟩ := pick_five second (distinct.filter _) roomB
    exact ⟨b,W,Or.inr rfl,wDistinct,fun i => (List.mem_filter.mp (inside i)).1,
      fun i => of_decide_eq_true (List.mem_filter.mp (inside i)).2⟩

private theorem five_from_anchor_budgets {N base : Nat}
    (sides : Bool → List (Fin N)) (cutDistinct : (pool sides).Nodup)
    (Z : List (Fin N)) (zDistinct : Z.Nodup) (nine : 9≤Z.length)
    (colour : EdgeColouring N) (blue : Fin 3)
    (simple : ∀ w∈Z,∀ a∈pool sides,∀ b∈pool sides,
      colour w a=blue → colour w b=blue → a=b)
    (budgets : ∀ i,(touchedAnchors sides Z colour blue i).length+base≤(sides i).length)
    (large : 2*base+2≤(pool sides).length) :
    ∃ (W : Fin 5 → Fin N) (clean : Bool → List (Fin N)),
      Function.Injective W ∧ (∀ j,W j∈Z) ∧
      (∀ i,(clean i).Nodup ∧ clean i⊆sides i ∧ base≤(clean i).length) ∧
      (∃ i,base+1≤(clean i).length) ∧
      ∀ i j,∀ a∈clean i,colour (W j) a≠blue := by
  classical
  let L := touchedAnchors sides Z colour blue
  have sideDistinct : ∀ i,(sides i).Nodup := by
    intro i;cases i
    · exact (List.nodup_append.mp cutDistinct).1
    · exact (List.nodup_append.mp cutDistinct).2.1
  have lInfo (i) (a) : a∈L i ↔ a∈sides i ∧ ∃ w∈Z,colour w a=blue := by
    simp [L,touchedAnchors]
  have build (W : Fin 5 → Fin N) (wDistinct : Function.Injective W) (wIn : ∀ j,W j∈Z)
      (banned : Bool → List (Fin N))
      (counts : ∀ i,(banned i).length+base≤(sides i).length)
      (slack : ∃ i,(banned i).length+base+1≤(sides i).length)
      (cover : ∀ i j,∀ a∈sides i,colour (W j) a=blue → a∈banned i) :
      ∃ (W : Fin 5 → Fin N) (clean : Bool → List (Fin N)),
        Function.Injective W ∧ (∀ j,W j∈Z) ∧
        (∀ i,(clean i).Nodup ∧ clean i⊆sides i ∧ base≤(clean i).length) ∧
        (∃ i,base+1≤(clean i).length) ∧
        ∀ i j,∀ a∈clean i,colour (W j) a≠blue := by
    let clean := fun i => available (sides i) (banned i)
    refine ⟨W,clean,wDistinct,wIn,?_,?_,?_⟩
    · intro i
      refine ⟨(sideDistinct i).filter _,?_,?_⟩
      · intro a aIn
        exact ((mem_available a _ _).mp aIn).1
      · have count := available_budget (sides i) (banned i) (sideDistinct i)
        change (sides i).length≤(clean i).length+(banned i).length at count
        have enough := counts i
        omega
    · obtain ⟨i,enough⟩ := slack
      refine ⟨i,?_⟩
      have count := available_budget (sides i) (banned i) (sideDistinct i)
      change (sides i).length≤(clean i).length+(banned i).length at count
      omega
    · intro i j a aIn edge
      have cleanInfo := (mem_available a (sides i) (banned i)).mp aIn
      exact cleanInfo.2 (cover i j a cleanInfo.1 edge)
  by_cases slack : ∃ i,(L i).length+base+1≤(sides i).length
  · obtain ⟨W,wDistinct,wIn⟩ := pick_five Z zDistinct (by omega)
    exact build W wDistinct wIn L budgets slack (by
      intro i j a aIn edge
      exact (lInfo i a).mpr ⟨aIn,W j,wIn j,edge⟩)
  · have exactBudget (i) : (L i).length+base=(sides i).length := by
      have lower := budgets i
      have notExtra : ¬(L i).length+base+1≤(sides i).length := fun enough => slack ⟨i,enough⟩
      change (L i).length+base≤(sides i).length at lower
      omega
    let allAnchors := L false++L true
    have allDistinct : allAnchors.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨(sideDistinct false).filter _,(sideDistinct true).filter _,?_⟩
      intro a aIn b bIn
      exact (List.nodup_append.mp cutDistinct).2.2 a ((lInfo false a).mp aIn).1
        b ((lInfo true b).mp bIn).1
    have two : 2≤allAnchors.length := by
      have first := exactBudget false
      have second := exactBudget true
      simp only [pool,List.length_append] at large
      simp only [allAnchors,List.length_append]
      omega
    let a := allAnchors[0]'(by omega)
    let b := allAnchors[1]'(by omega)
    have aIn : a∈allAnchors := List.getElem_mem _
    have bIn : b∈allAnchors := List.getElem_mem _
    have different : a≠b := by
      intro equal
      have impossible : (0 : Nat)=1 := allDistinct.eq_of_getElem_eq _ _ equal
      omega
    have inPool (u) (inside : u∈allAnchors) : u∈pool sides := by
      rcases List.mem_append.mp inside with first | second
      · exact List.mem_append_left _ ((lInfo false u).mp first).1
      · exact List.mem_append_right _ ((lInfo true u).mp second).1
    obtain ⟨anchor,W,which,wDistinct,wIn,avoid⟩ :=
      five_avoid_one_anchor Z zDistinct nine colour blue a b (by
        intro w wIn wa wb
        exact different (simple w wIn a (inPool a aIn) b (inPool b bIn) wa wb))
    have anchorIn : anchor∈allAnchors := which.elim (fun equal => equal ▸ aIn) (fun equal => equal ▸ bIn)
    have owner : ∃ i,anchor∈L i := by
      rcases List.mem_append.mp anchorIn with first | second
      · exact ⟨false,first⟩
      · exact ⟨true,second⟩
    obtain ⟨side,owned⟩ := owner
    let banned := fun i => if i=side then (L i).erase anchor else L i
    have counts (i) : (banned i).length+base≤(sides i).length := by
      have less : (banned i).length≤(L i).length := by
        by_cases same : i=side
        · simp only [banned,ite_eq_left same]
          exact List.length_erase_le
        · simp only [banned,ite_eq_right same]
          exact Nat.le_refl _
      have bound := exactBudget i
      omega
    have extra : (banned side).length+base+1≤(sides side).length := by
      have erased := List.length_erase_of_mem owned
      have positive := List.length_pos_of_mem owned
      have bound := exactBudget side
      simp only [banned,ite_eq_left rfl]
      omega
    apply build W wDistinct wIn banned counts ⟨side,extra⟩
    intro i j u uIn edge
    have touched : u∈L i := (lInfo i u).mpr ⟨uIn,W j,wIn j,edge⟩
    by_cases same : i=side
    · simp only [banned,ite_eq_left same]
      apply (List.mem_erase_of_ne ?_).mpr touched
      intro equal
      exact avoid j (equal ▸ edge)
    · simpa only [banned,ite_eq_right same] using touched

theorem recruit_five_clean_witnesses_with_margin {m lower upper : Nat} (six : 6≤m)
    (sides : Bool → List (Fin (8*m+1))) (cutDistinct : (pool sides).Nodup)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → colour a b≠blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower≤2*m-2) (high : 2*m-1≤upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (large : 7*m-4≤(pool sides).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4) :
    ∃ (W : Fin 5 → Fin (8*m+1)) (clean : Bool → List (Fin (8*m+1))),
      Function.Injective W ∧ (∀ j,W j∈witnesses sides colour blue) ∧
      (∀ j,W j∉pool sides) ∧
      (∀ i,(clean i).Nodup ∧ clean i⊆sides i ∧ 3*m≤(clean i).length) ∧
      (∃ i,3*m+1≤(clean i).length) ∧
      ∀ i j,∀ a∈clean i,colour (W j) a≠blue := by
  classical
  obtain ⟨zDistinct,nine,zOutside,zSimple,_⟩ := nine_simple_witnesses_and_clean_sides six sides cutDistinct
    colour symmetric blue independent paths low high cycleFree large stableCap
  have sideDistinct : ∀ i,(sides i).Nodup := by
    intro i;cases i
    · exact (List.nodup_append.mp cutDistinct).1
    · exact (List.nodup_append.mp cutDistinct).2.1
  have apart : ∀ i,∀ a∈sides i,∀ b∈sides (!i),a≠b := by
    intro i;cases i
    · exact (List.nodup_append.mp cutDistinct).2.2
    · intro a aIn b bIn
      exact Ne.symm ((List.nodup_append.mp cutDistinct).2.2 b bIn a aIn)
  let E := ActualBipartiteLayers.exterior sides
  have extDistinct : E.Nodup := (List.nodup_finRange (8*m+1)).filter _
  have extOutside : ∀ w∈E,w∉pool sides := by
    intro w wIn
    exact ((mem_available w (List.finRange (8*m+1)) (pool sides)).mp wIn).2
  have budgets := budgets_from_actual_simple_domain (by omega) sides sideDistinct apart E extDistinct extOutside
    colour symmetric blue independent paths low high cycleFree stableCap
  have anchorBudgets (i) :
      (touchedAnchors sides (witnesses sides colour blue) colour blue i).length+3*m≤(sides i).length := by
    have count := budgets i
    change (multiple sides E colour blue i).length+
      (touchedAnchors sides (witnesses sides colour blue) colour blue i).length+
      (sides (!i)).length≤4*m-4 at count
    have mass : (sides i).length+(sides (!i)).length=(pool sides).length := by
      cases i <;> simp [pool,Nat.add_comm]
    omega
  have mass : 2*(3*m)+2≤(pool sides).length := by omega
  obtain ⟨W,clean,wDistinct,wIn,cleanInfo,slack,noBlue⟩ :=
    five_from_anchor_budgets (base:=3*m) sides cutDistinct (witnesses sides colour blue)
      zDistinct nine colour blue zSimple anchorBudgets mass
  exact ⟨W,clean,wDistinct,wIn,fun j => zOutside _ (wIn j),cleanInfo,slack,noBlue⟩

#check recruit_five_clean_witnesses_with_margin
#print axioms recruit_five_clean_witnesses_with_margin

end Erdos556External.FiveWitnessCleaning
