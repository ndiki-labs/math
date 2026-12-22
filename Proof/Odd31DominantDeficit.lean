module
import all Odd31DeficitHamilton
import all Odd31CliquePairCycle
import all Erdos556External.LowDeficitFirstColour
import all Erdos556External.SelectedDegreeBudget
import all EvenSeparatorHamiltonian

namespace Erdos556External.Odd31DominantDeficit
open RamseyC9 SimpleGraph EdgeDeficitBudget ShortRemainderDense LowDeficitRemainder EvenSeparatorInsertion
set_option autoImplicit false

private theorem selected_weight {V : Type} (xs : List V) (f : V→Nat) (k : Nat) :
    k*(xs.filter (fun v=>decide (k≤f v))).length≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases takes : k≤f x
    · simp only [List.filter_cons,decide_eq_true takes,ite_true,List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · simp only [List.filter_cons,decide_eq_false_iff_not.mpr takes,Bool.false_eq_true,ite_false,
        List.map_cons,List.sum_cons]
      omega


private theorem bad_rows_bound {N m k : Nat} (G : Graph N) (ys : List (Fin N))
    (once : ys.Nodup)
    (tight : (missing G).edgeCountIn ys+Nat.choose k 2<k*(m-1)) :
    (ys.filter (fun v=>decide (bad G m ys v))).length<k := by
  classical
  by_contra! many
  let all := ys.filter (fun v=>decide (bad G m ys v))
  let selected := all.take k
  have size : selected.length=k := by
    simp only [selected,List.length_take]
    exact Nat.min_eq_left many
  have sub : selected.Sublist ys := (List.take_sublist k all).trans List.filter_sublist
  have each (v : Fin N) (inside : v∈selected) : m-1≤(missing G).degreeIn ys v := by
    have data := List.mem_filter.mp ((List.take_sublist k all).subset inside)
    exact of_decide_eq_true data.2
  have filterAll : (selected.filter (fun v=>decide (m-1≤(missing G).degreeIn ys v)))=selected :=
    List.filter_eq_self.mpr (fun v h=>decide_eq_true (each v h))
  have lower := selected_weight selected ((missing G).degreeIn ys) (m-1)
  rw [filterAll,size,Nat.mul_comm (m-1) k] at lower
  have ledger := SelectedDegreeBudget.list_rows (missing G) ys selected once (once.sublist sub) sub.subset
  rw [size] at ledger
  omega

private theorem erase_degree_bound {N : Nat} (G : Graph N) (xs : List (Fin N))
    (x z : Fin N) (present : z∈xs) : G.degreeIn xs x≤G.degreeIn (xs.erase z) x+1 := by
  classical
  have raw := (List.perm_cons_erase present).countP_eq (fun y=>decide (G.Adj x y))
  change G.degreeIn xs x=(z::xs.erase z).countP _ at raw
  by_cases edge : G.Adj x z
  · simp only [List.countP_cons,decide_eq_true edge,ite_true] at raw
    change G.degreeIn xs x=G.degreeIn (xs.erase z) x+1 at raw
    exact raw.le
  simp only [List.countP_cons,decide_eq_false_iff_not.mpr edge,Bool.false_eq_true,ite_false,
    Nat.add_zero] at raw
  change G.degreeIn xs x=G.degreeIn (xs.erase z) x at raw
  omega

private theorem erase_degree_self {N : Nat} (G : Graph N) (xs : List (Fin N))
    (x : Fin N) (present : x∈xs) : G.degreeIn xs x=G.degreeIn (xs.erase x) x := by
  classical
  have raw := (List.perm_cons_erase present).countP_eq (fun y=>decide (G.Adj x y))
  change G.degreeIn xs x=(x::xs.erase x).countP _ at raw
  simp only [List.countP_cons,decide_eq_false_iff_not.mpr (G.loopless x),Bool.false_eq_true,
    ite_false,Nat.add_zero] at raw
  exact raw

theorem remove_one {N m : Nat} (G : Graph N) (xs : List (Fin N))
    (once : xs.Nodup) (length : xs.length=2*m+1) (fixed : m=31)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G (2*m+1))
    (few : (missing G).edgeCountIn xs≤118) :
    ∃ z∈xs,let ys := xs.erase z
      (∀ x∈ys,3≤G.degreeIn ys x) ∧
      (ys.filter (fun v=>decide (bad G m ys v))).length≤2 ∧
      ((missing G).edgeCountIn xs≤80 → (ys.filter (fun v=>decide (bad G m ys v))).length=0 ∧
        (missing G).edgeCountIn ys+60≤(missing G).edgeCountIn xs) ∧
      (missing G).edgeCountIn ys+31≤(missing G).edgeCountIn xs ∧
      (missing G).edgeCountIn ys≤86 := by
  classical
  let D := missing G
  let defects := xs.toFinset.image (D.degreeIn xs)
  obtain ⟨sample,inList⟩ := List.exists_mem_of_ne_nil xs (by
    intro empty
    simp [empty] at length)
  have hasDefect : defects.Nonempty :=
    ⟨D.degreeIn xs sample,Finset.mem_image.mpr ⟨sample,List.mem_toFinset.mpr inList,rfl⟩⟩
  obtain ⟨z,zIn,zAt⟩ := Finset.mem_image.mp (defects.max'_mem hasDefect)
  have member : z∈xs := List.mem_toFinset.mp zIn
  have maximal (x : Fin N) (hx : x∈xs) : D.degreeIn xs x≤D.degreeIn xs z := by
    rw [zAt]
    exact defects.le_max' _ (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩)
  have lossEnough : 31≤D.degreeIn xs z := by
    by_contra! low
    let A := xs.toFinset
    have cardA : A.card=2*m+1 := (List.toFinset_card_of_nodup once).trans length
    have equivalent : A.toList.Perm xs := by
      apply (List.perm_ext_iff_of_nodup A.nodup_toList once).mpr
      intro x
      simp [A]
    have sufficient (x : Fin N) (hx : x∈A) : m+1≤G.degreeIn A.toList x := by
      have mem : x∈xs := List.mem_toFinset.mp hx
      have top := maximal x mem
      have part := degrees_partition G xs x
      rw [DominantColourDensity.distinct_other_count xs once x mem, length] at part
      have same : G.degreeIn A.toList x = G.degreeIn xs x := equivalent.countP_eq _
      rw [same]
      change G.degreeIn xs x+D.degreeIn xs x=2*m+1-1 at part
      omega
    have zA : z∈A := List.mem_toFinset.mpr member
    obtain ⟨y,hy,edge⟩ : ∃ y∈A.toList,G.Adj z y := by
      by_contra! no
      have gone := CutEdgeBudget.degree_zero G A.toList z no
      have high := sufficient z zA
      omega
    have ore := EvenSeparatorHamiltonian.minimum_ore G A (by omega) sufficient
    obtain ⟨R,_,_⟩ := EvenSeparatorHamiltonian.through_edge G A (by omega)
      ore z y zA (Finset.mem_toList.mp hy) edge
    exact avoid (cardA ▸ R.exact)
  have lossLow (dense : D.edgeCountIn xs≤80) : 60≤D.degreeIn xs z := by
    by_contra! cap
    have exactSize : xs.length=63 := by omega
    have atLeastThree (v : Fin N) (mem : v∈xs) : 3≤G.degreeIn xs v := by
      have maxRow := maximal v mem
      have total := degrees_partition G xs v
      rw [DominantColourDensity.distinct_other_count xs once v mem,exactSize] at total
      change G.degreeIn xs v+D.degreeIn xs v=62 at total
      omega
    apply avoid
    have exactCycle := Odd31DeficitHamilton.exact_cycle G xs once exactSize atLeastThree dense
    have lengthCycle : 2*m+1=63 := by omega
    rwa [lengthCycle]
  have lossMore (border : D.edgeCountIn xs=118) : 32≤D.degreeIn xs z := by
    by_contra! cap
    have order : xs.length=63 := by omega
    have enough (v : Fin N) (mem : v∈xs) : 31≤G.degreeIn xs v := by
      have maxRow := maximal v mem
      have total := degrees_partition G xs v
      rw [DominantColourDensity.distinct_other_count xs once v mem,order] at total
      change G.degreeIn xs v+D.degreeIn xs v=62 at total
      omega
    apply avoid
    have exactCycle := Odd31DeficitHamilton.exact_cycle_high G xs once order enough (by omega)
    rwa [show 2*m+1=63 by omega]
  let ys := xs.erase z
  have loss := D.edgeCountIn_erase member
  change D.edgeCountIn xs=D.edgeCountIn ys+D.degreeIn xs z at loss
  refine ⟨z,member,?_⟩
  change (∀ x∈ys,3≤G.degreeIn ys x) ∧ (ys.filter (fun v=>decide (bad G m ys v))).length≤2 ∧
    (D.edgeCountIn xs≤80 → (ys.filter (fun v=>decide (bad G m ys v))).length=0 ∧
        D.edgeCountIn ys+60≤D.edgeCountIn xs) ∧
    D.edgeCountIn ys+31≤D.edgeCountIn xs ∧ D.edgeCountIn ys≤86
  constructor
  · intro x hx
    have xData : x≠z ∧ x∈xs := (once.mem_erase_iff).mp hx
    have weakness : D.degreeIn xs x≤D.degreeIn xs z := by
      rw [zAt]
      exact defects.le_max' _ (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr xData.2,rfl⟩)
    have both := SelectedDegreeBudget.list_rows D xs [x,z] once (by simp [xData.1]) (by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact xData.2
      exact member)
    change D.degreeIn xs x+D.degreeIn xs z≤D.edgeCountIn xs+1 at both
    have total := degrees_partition G ys x
    have cardinal : ys.length=2*m := by
      dsimp only [ys]
      rw [List.length_erase_of_mem member,length]
      omega
    rw [DominantColourDensity.distinct_other_count ys (once.erase z) x hx,cardinal] at total
    have erased : D.degreeIn ys x≤D.degreeIn xs x :=
      (List.erase_sublist (a := z) (l := xs)).countP_le
    change D.edgeCountIn xs≤118 at few
    change G.degreeIn ys x+D.degreeIn ys x=2*m-1 at total
    have raw := (List.perm_cons_erase member).countP_eq (fun y=>decide (D.Adj x y))
    change D.degreeIn xs x=(z::ys).countP _ at raw
    by_cases defect : D.Adj x z
    · simp only [List.countP_cons,decide_eq_true defect,ite_true] at raw
      change D.degreeIn xs x=D.degreeIn ys x+1 at raw
      omega
    simp only [List.countP_cons,decide_eq_false_iff_not.mpr defect] at raw
    change D.degreeIn xs x=D.degreeIn ys x at raw
    have erasedX := D.edgeCountIn_erase hx
    change D.edgeCountIn ys=D.edgeCountIn (ys.erase x)+D.degreeIn ys x at erasedX
    by_contra! low
    have boundary : D.edgeCountIn xs=118 := by omega
    have missingX : D.degreeIn xs x=59 := by omega
    have missingZ : D.degreeIn xs z=59 := by omega
    have xz : G.Adj x z := by
      by_contra no
      exact defect ⟨xData.1,no⟩
    let U := ys.erase x
    have deletion := D.edgeCountIn_erase hx
    change D.edgeCountIn ys=D.edgeCountIn U+D.degreeIn ys x at deletion
    have perfect : D.edgeCountIn U=0 := by omega
    have uSize : U.length=61 := by
      dsimp only [U]
      rw [List.length_erase_of_mem hx,cardinal]
      omega
    have xOriginal := degrees_partition G xs x
    have zOriginal := degrees_partition G xs z
    rw [DominantColourDensity.distinct_other_count xs once x xData.2,length] at xOriginal
    rw [DominantColourDensity.distinct_other_count xs once z member,length] at zOriginal
    change G.degreeIn xs x+D.degreeIn xs x=2*m+1-1 at xOriginal
    change G.degreeIn xs z+D.degreeIn xs z=2*m+1-1 at zOriginal
    have xPreserved := erase_degree_self G ys x hx
    have zPreserved := erase_degree_self G xs z member
    have xBound := erase_degree_bound G xs x z member
    have zBound := erase_degree_bound G ys z x hx
    change G.degreeIn ys x=G.degreeIn U x at xPreserved
    change G.degreeIn xs z=G.degreeIn ys z at zPreserved
    change G.degreeIn xs x≤G.degreeIn ys x+1 at xBound
    change G.degreeIn ys z≤G.degreeIn U z+1 at zBound
    have xo : x∉U := by
      intro mem
      exact ((once.erase z).mem_erase_iff.mp mem).1 rfl
    have zo : z∉U := by
      intro mem
      exact (once.mem_erase_iff.mp (List.erase_subset mem)).1 rfl
    apply avoid
    rw [show 2*m+1=63 by omega]
    exact Odd31CliquePairCycle.exact_cycle G U ((once.erase z).erase x) uSize perfect
      x z xData.1 xo zo xz (by omega) (by omega)
  have largeBound : D.edgeCountIn ys+Nat.choose 3 2<3*(m-1) := by
    change D.edgeCountIn xs≤118 at few
    have value : Nat.choose 3 2=3 := by decide
    rw [value]
    omega
  have maxTwo := bad_rows_bound G ys (once.erase z) largeBound
  have enoughSaved : D.edgeCountIn ys≤86 := by
    change D.edgeCountIn xs≤118 at few
    by_cases border : D.edgeCountIn xs=118
    · have more := lossMore border
      omega
    omega
  refine ⟨by omega,?_,by omega,enoughSaved⟩
  intro dense
  have largeLoss := lossLow dense
  have smallBound : D.edgeCountIn ys+Nat.choose 1 2<1*(m-1) := by
    have value : Nat.choose 1 2=0 := by decide
    rw [value]
    omega
  have noBad := bad_rows_bound G ys (once.erase z) smallBound
  exact ⟨by omega,by omega⟩

#print axioms remove_one
end Erdos556External.Odd31DominantDeficit
