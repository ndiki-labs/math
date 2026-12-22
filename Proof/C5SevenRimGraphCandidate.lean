module
public meta import Lean.PrivateName
import all C13GirthNineExterior
import all C13RimExterior
import all C12SpokeNormalization
import all C13BipartiteDefects
import all C5SevenRimProfiles
import all C13BipartiteThreePath
import Lean
import all C13ExteriorRimSplice
import all Erdos556External.C5NineMatchingGraph

/-! Christian Hissibini, private. A dense non-bipartite colour of
order 17 with no pentagon either has a triangle or has a shortest
seven-cycle whose actual exterior is a dense bipartite cut. -/
namespace Erdos556External.C5DenseShortestOdd

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior
open C13BipartiteDefects C13OddRimBudget
open C12ShortCircumference (relation edge_count)
open scoped BigOperators
set_option autoImplicit false

theorem classify (G : Graph 17) (dense : 46≤G.edgeCount)
    (odd : ¬(relation G).Bipartite) (avoid : ¬G.ContainsCycle 5) :
    Nonempty (Rim G 3) ∨
      ∃ r : Rim G 7, ∃ E : Exterior G r, ∃ part : Fin 10→Bool,
        MissingShorterOdd G 7 ∧ 19≤E.graph.edgeCount ∧
        G.edgeCount≤7+(∑ i,E.contact i)+E.graph.edgeCount ∧
        (∀ x y,(relation E.graph).Adj x y → part x≠part y) ∧
        (∀ c : Bool,3≤(side part c).card ∧ (side part c).card≤7) := by
  classical
  obtain ⟨k,lower,parity,⟨r⟩,shorter⟩ := C13ActualGirth.actual_shortest_odd G odd
  have noFive : k≠5 := by intro equal;exact avoid (equal ▸ exactRim G r)
  have top : k≤7 := by
    by_contra! open_
    have rest : 17-k≤8 := by omega
    have bill := physical G r parity (by omega) shorter ((17-k)*(17-k)/4)
      (fun H none=>ActualMantelCore.edge_bound H
        (triangle_free_of_no_three H (none 3 (by decide) (by omega))))
    have area := Nat.div_le_div_right (c:=4) (Nat.mul_le_mul rest rest)
    change (17-k)*(17-k)/4≤16 at area
    omega
  have sizes : k=3 ∨ k=7 := by omega
  rcases sizes with rfl | rfl
  · exact .inl ⟨r⟩
  obtain ⟨E,whole⟩ := exists_exterior G r (by decide) shorter
  have caps := Finset.sum_le_sum (s:=Finset.univ)
    (fun x : Fin 10=>fun _=>E.cap (by decide) (by decide) shorter x)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at caps
  have limit : (∑ i,E.contact i)≤20 := caps
  have extDense : 19≤E.graph.edgeCount := by omega
  have bipartite : (relation E.graph).Bipartite := by
    by_contra h
    obtain ⟨g,lower,parity,⟨R⟩,shortest⟩ := C13ActualGirth.actual_shortest_odd E.graph h
    have long : 7≤g := by
      by_contra! low
      exact E.missing shorter g parity low (exactRim E.graph R)
    have rest : 10-g≤3 := by omega
    have bill := physical E.graph R parity (by omega) shortest ((10-g)*(10-g)/4)
      (fun H none=>ActualMantelCore.edge_bound H
        (triangle_free_of_no_three H (none 3 (by decide) (by omega))))
    have area := Nat.div_le_div_right (c:=4) (Nat.mul_le_mul rest rest)
    change (10-g)*(10-g)/4≤2 at area
    change E.graph.edgeCount≤2*10-g+(10-g)*(10-g)/4 at bill
    omega
  obtain ⟨part,proper⟩ := bipartite
  refine .inr ⟨r,E,part,shorter,extDense,whole,proper,?_⟩
  intro c
  let a := (side part c).card
  let b := (side part (!c)).card
  have all := size_sum part c
  change a+b=10 at all
  have bill := oriented (relation E.graph) part proper c
  rw [edge_count] at bill
  change E.graph.edgeCount+_ = a*b at bill
  have needed : 19≤a*b := by omega
  have bounds : ∀ a b : Fin 11,a.val+b.val=10 → 19≤a.val*b.val →
      3≤a.val ∧ a.val≤7 := by decide +kernel
  exact bounds ⟨a,by omega⟩ ⟨b,by omega⟩ all needed

set_option pp.fullNames true in
#check @classify
#print axioms classify

end Erdos556External.C5DenseShortestOdd

/-! Christian Hissibini, private. The same contact and edge
classification applies to the actual shortest odd rims in C5 and C13. -/
namespace Erdos556External.OddRimContactTypes

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

theorem positions {n k : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (odd : k%2=1) (large : 5≤k) (shorter : MissingShorterOdd G k) (x : Fin (n-k)) :
    touches r (E.label x)=∅ ∨ (∃ i,touches r (E.label x)={i}) ∨
      (∃ i,touches r (E.label x)={i,cycleStep i 2}) := by
  classical
  let F := touches r (E.label x)
  have atMost : F.card≤2 := E.cap odd large shorter x
  by_cases empty : F=∅
  · exact Or.inl empty
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  by_cases exactly : F.erase a=∅
  · have singleton : F={a} := by
      ext y
      rw [Finset.mem_singleton]
      refine ⟨?_,fun eq=>eq.symm ▸ ha⟩
      intro inside
      by_contra notEqual
      exact Finset.notMem_empty y (exactly ▸ Finset.mem_erase.mpr ⟨notEqual,inside⟩)
    exact Or.inr (Or.inl ⟨a,singleton⟩)
  obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr exactly
  obtain ⟨distinct,inF⟩ := Finset.mem_erase.mp hb
  have same : ({a,b} : Finset (Fin k))=F := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | same
      · exact ha
      obtain rfl := Finset.mem_singleton.mp same
      exact inF
    rw [Finset.card_insert_of_notMem (by simpa using distinct.symm),Finset.card_singleton]
    exact atMost
  obtain ⟨s,move⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a s.val=b at move
  rcases spoke_gap G r odd large shorter (E.label x) (E.fresh x) a s.isLt
    ha (move.symm ▸ inF) with zero | two | back
  · rw [zero] at move
    have origin : cycleStep a 0=a := by
      apply Fin.ext
      change (a.val+0)%k=a.val
      simp [Nat.mod_eq_of_lt a.isLt]
    exact (distinct (move.symm.trans origin)).elim
  · rw [two] at move
    exact .inr (.inr ⟨a,by rw [move];exact same.symm⟩)
  have reverse := shift_reverse a b s.isLt.le move.symm
  rw [back,show k-(k-2)=2 by omega] at reverse
  refine .inr (.inr ⟨b,?_⟩)
  change F={b,cycleStep b 2}
  rw [←same,reverse]
  ext j
  simp [or_comm]

theorem even_arc_of_edge {n k : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (shorter : MissingShorterOdd G k) {x y : Fin (n-k)}
    (physical : (relation E.graph).Adj x y) {a : Fin k} (d : Nat) (fit : d<k) (even : d%2=0)
    (first : a∈touches r (E.label x)) (last : cycleStep a d∈touches r (E.label y)) :
    k≤d+3 := by
  have actual : G.adj (E.label x) (E.label y)=true := physical
  have distinct : E.label x≠E.label y := by
    intro equal
    rw [equal,G.loopless] at actual
    cases actual
  by_contra! small
  exact shorter (d+3) (by omega) small
    (addTwo G r fit (E.label y) (E.label x) (E.fresh y) (E.fresh x) distinct.symm
      ((G.symm _ _).trans actual) a first last)

#print axioms positions
#print axioms even_arc_of_edge

end Erdos556External.OddRimContactTypes

/-! Christian Hissibini, private. Give an actual vertex set whose
induced graph is a matching the pair labels consumed by the C5 reduction. -/
namespace Erdos556External.C5ArrangeMatching

open RamseyC9
set_option autoImplicit false
set_option maxRecDepth 16384

def UniqueNeighbour {n : Nat} (H : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ x∈S,∀ y∈S,∀ z∈S,H.Adj x y→H.Adj x z→y=z

def respectsPairs {n : Nat} (H : Graph n) (L : List (Fin n)) : Prop :=
  ∀ (i j : Nat) (hi : i<L.length) (hj : j<L.length),
    i/2≠j/2 → ¬H.Adj L[i] L[j]

private theorem arranged {n : Nat} (H : Graph n) (k : Nat) :
    ∀ S : Finset (Fin n),S.card=k → UniqueNeighbour H S →
      ∃ L : List (Fin n),L.Nodup ∧ L.toFinset=S ∧ respectsPairs H L := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S order low
    by_cases has : ∃ x∈S,∃ y∈S,H.Adj x y
    · obtain ⟨x,hx,y,hy,xy⟩ := has
      have xyNe : x≠y := fun eq=>H.loopless x (eq.symm ▸ xy)
      let residual := (S.erase x).erase y
      have residualInside : residual⊆S :=
        (Finset.erase_subset y (S.erase x)).trans (Finset.erase_subset x S)
      have residualSmall : residual.card<k := by
        have still : y∈S.erase x := Finset.mem_erase.mpr ⟨xyNe.symm,hy⟩
        change ((S.erase x).erase y).card<k
        rw [Finset.card_erase_of_mem still,Finset.card_erase_of_mem hx,order]
        have positive := Finset.card_pos.mpr ⟨x,hx⟩
        omega
      obtain ⟨tail,tailND,tailSet,tailPairs⟩ := ih residual.card residualSmall residual rfl
        (fun x hx y hy z hz=>low x (residualInside hx) y (residualInside hy) z (residualInside hz))
      have outsideTail (v : Fin n) (hv : v∈tail) : v≠x ∧ v≠y ∧ v∈S := by
        have inRes : v∈residual := tailSet ▸ List.mem_toFinset.mpr hv
        obtain ⟨noY,inErase⟩ := Finset.mem_erase.mp inRes
        obtain ⟨noX,inS⟩ := Finset.mem_erase.mp inErase
        exact ⟨noX,noY,inS⟩
      have xFree : x∉tail := fun h=>(outsideTail x h).1 rfl
      have yFree : y∉tail := fun h=>(outsideTail y h).2.1 rfl
      let L := x::y::tail
      have LSet : L.toFinset=S := by
        ext v
        rw [List.mem_toFinset]
        constructor
        · intro contains
          rcases List.mem_cons.mp contains with rfl | rest
          · exact hx
          rcases List.mem_cons.mp rest with rfl | ht
          · exact hy
          exact (outsideTail v ht).2.2
        intro contains
        by_cases first : v=x
        · exact List.mem_cons.mpr (Or.inl first)
        by_cases last : v=y
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl last)))
        have inRes : v∈residual := Finset.mem_erase.mpr ⟨last,Finset.mem_erase.mpr ⟨first,contains⟩⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp (tailSet.symm ▸ inRes)))
      refine ⟨L,List.nodup_cons.mpr ⟨by simpa [xyNe] using xFree,
        List.nodup_cons.mpr ⟨yFree,tailND⟩⟩,LSet,?_⟩
      have fromPair {v : Fin n} (pair : v=x ∨ v=y) (u : Fin n) (hu : u∈tail) : ¬H.Adj v u := by
        intro edge
        obtain ⟨nx,ny,hs⟩ := outsideTail u hu
        rcases pair with atX | atY
        · rw [atX] at edge
          exact ny (low x hx u hs y hy edge xy)
        rw [atY] at edge
        exact nx (low y hy u hs x hx edge (H.symmetric xy))
      have first (i : Nat) (hi : i<L.length) (small : i<2) : L[i]=x ∨ L[i]=y := by
        have val : i=0 ∨ i=1 := by omega
        rcases val with rfl | rfl
        · exact .inl rfl
        exact .inr rfl
      have tailPos (i : Nat) (hi : i<L.length) (large : 2≤i) : i-2<tail.length := by
        change i<tail.length+2 at hi
        omega
      have shifted (i : Nat) (hi : i<L.length) (large : 2≤i) :
          L[i]=tail[i-2]'(tailPos i hi large) := by
        obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le large
        subst i
        simp [L,Nat.add_comm 2 j]
      intro i j hi hj separate adjacent
      by_cases iSmall : i<2 <;> by_cases jSmall : j<2
      · exact separate (by omega)
      · rw [shifted j hj (by omega)] at adjacent
        exact fromPair (first i hi iSmall) _ (List.getElem_mem _) adjacent
      · rw [shifted i hi (by omega)] at adjacent
        exact fromPair (first j hj jSmall) _ (List.getElem_mem _) (H.symmetric adjacent)
      rw [shifted i hi (by omega),shifted j hj (by omega)] at adjacent
      exact tailPairs (i-2) (j-2) (tailPos i hi (by omega)) (tailPos j hj (by omega))
        (by omega) adjacent
    refine ⟨S.toList,Finset.nodup_toList _,by simp,?_⟩
    intro i j hi hj _ adjacent
    exact has ⟨_,Finset.mem_toList.mp (List.getElem_mem hi),
      _,Finset.mem_toList.mp (List.getElem_mem hj),adjacent⟩

theorem label {n : Nat} (H : Graph n) (S : Finset (Fin n)) (size : S.card=9)
    (low : UniqueNeighbour H S) :
    ∃ f : Fin 9→Fin n,Function.Injective f ∧ (∀ i,f i∈S) ∧
      ∀ i j : Fin 9,i.val/2≠j.val/2→¬H.Adj (f i) (f j) := by
  obtain ⟨L,once,exactSet,pairs⟩ := arranged H 9 S size low
  have length : L.length=9 := by
    have count := List.toFinset_card_of_nodup once
    rw [exactSet,size] at count
    exact count.symm
  let f (i : Fin 9) := L[i.val]'(by rw [length];exact i.isLt)
  refine ⟨f,?_,?_,?_⟩
  · intro i j equal
    exact Fin.ext (once.eq_of_getElem_eq (by rw [length];exact i.isLt)
      (by rw [length];exact j.isLt) equal)
  · intro i
    exact exactSet ▸ List.mem_toFinset.mpr (List.getElem_mem _)
  intro i j apart
  exact pairs i.val j.val _ _ apart

set_option pp.fullNames true in
#check @label
#print axioms label

end Erdos556External.C5ArrangeMatching

/-! Christian Hissibini, private. Identify the fifteen contact
types of the actual seven-rim and justify the Boolean adjacency filter
on genuine edges in its exterior. -/
namespace Erdos556External.C5SevenRimGeometry

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C5SevenRimProfiles
open RamseyC9 (cycleStep)
set_option autoImplicit false

def typeMask (t : Fin 15) : Nat :=
  labels[t.val]'(by change t.val<15;exact t.isLt)

def maskSet (m : Nat) : Finset (Fin 7) :=
  Finset.univ.filter (fun i=>m.testBit i.val)

private theorem singles : ∀ i : Fin 7,∃ t : Fin 15,maskSet (typeMask t)={i} := by decide +kernel
private theorem doubles : ∀ i : Fin 7,∃ t : Fin 15,maskSet (typeMask t)={i,cycleStep i 2} := by
  decide +kernel

theorem physical_type {n : Nat} (G : Graph n) (r : Rim G 7) (E : Exterior G r)
    (shorter : MissingShorterOdd G 7) (v : Fin (n-7)) :
    ∃ t : Fin 15,touches r (E.label v)=maskSet (typeMask t) := by
  rcases OddRimContactTypes.positions G r E (by decide) (by decide) shorter v with empty | single | pair
  · exact ⟨0,empty.trans (by decide : maskSet (typeMask 0)=∅).symm⟩
  · obtain ⟨i,equal⟩ := single
    obtain ⟨t,mask⟩ := singles i
    exact ⟨t,equal.trans mask.symm⟩
  obtain ⟨i,equal⟩ := pair
  obtain ⟨t,mask⟩ := doubles i
  exact ⟨t,equal.trans mask.symm⟩

private theorem arc : ∀ i j : Fin 7,cycleStep i ((j.val+7-i.val)%7)=j := by decide +kernel

theorem physical_fit {n : Nat} (G : Graph n) (r : Rim G 7) (E : Exterior G r)
    (shorter : MissingShorterOdd G 7) {x y : Fin (n-7)} {a b : Fin 15}
    (typeX : touches r (E.label x)=maskSet (typeMask a))
    (typeY : touches r (E.label y)=maskSet (typeMask b))
    (actual : (relation E.graph).Adj x y) : fit (typeMask a) (typeMask b)=true := by
  unfold fit
  apply List.all_eq_true.mpr
  intro i inI
  cases flagI : (typeMask a).testBit i
  · simp
  simp only [Bool.not_true,Bool.false_or]
  apply List.all_eq_true.mpr
  intro j inJ
  cases flagJ : (typeMask b).testBit j
  · simp
  simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
  let ix : Fin 7 := ⟨i,List.mem_range.mp inI⟩
  let iy : Fin 7 := ⟨j,List.mem_range.mp inJ⟩
  let d := (j+7-i)%7
  have limit : d<7 := Nat.mod_lt _ (by decide)
  have goes : cycleStep ix d=iy := arc ix iy
  have first : ix∈touches r (E.label x) := typeX.symm ▸
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,flagI⟩
  have second : iy∈touches r (E.label y) := typeY.symm ▸
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,flagJ⟩
  change 4≤if d%2=0 then d else 7-d
  by_cases even : d%2=0
  · rw [if_pos even]
    have enough := OddRimContactTypes.even_arc_of_edge G r E shorter actual d limit even first
      (goes.symm ▸ second)
    omega
  rw [if_neg even]
  have backwards := shift_reverse ix iy limit.le goes.symm
  have enough := OddRimContactTypes.even_arc_of_edge G r E shorter ((relation E.graph).symmetric actual)
    (7-d) (by omega) (by omega) second (backwards ▸ first)
  omega

#print axioms physical_type
#print axioms physical_fit

end Erdos556External.C5SevenRimGeometry

/-! Christian Hissibini, private. A reflected matching on a rim
mask, and the vertices of that mask whose incident rim edges are absent. -/
namespace Erdos556External.C5SevenRimMaskGeometry

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation)
open C5SevenRimProfiles C5SevenRimGeometry
open RamseyC9 (cycleStep)
set_option autoImplicit false

private theorem previous_iff : ∀ i j : Fin 7,Erdos556.next j=i ↔ j=cycleStep i 6 := by
  decide +kernel

private theorem next_step : ∀ i : Fin 7,Erdos556.next i=cycleStep i 1 := by
  decide +kernel

private theorem val_next : ∀ i : Fin 7,(cycleStep i 1).val=(i.val+1)%7 := by decide +kernel
private theorem val_prev : ∀ i : Fin 7,(cycleStep i 6).val=(i.val+6)%7 := by decide +kernel

theorem rimEdge {n : Nat} (G : Graph n) (r : Rim G 7) (shorter : MissingShorterOdd G 7)
    {i j : Fin 7} (edge : (relation G).Adj (r.vertices i) (r.vertices j)) :
    j=cycleStep i 6 ∨ j=cycleStep i 1 := by
  by_cases direct : Erdos556.next i=j
  · exact .inr (direct.symm.trans (next_step i))
  by_cases back : Erdos556.next j=i
  · exact .inl ((previous_iff i j).mp back)
  have gone := chord_absent G r (by decide) shorter i j direct back
  change G.adj (r.vertices i) (r.vertices j)=true at edge
  rw [gone] at edge
  cases edge

theorem reports_degree {m : Nat} (member : m∈masks) (i : Fin 7) (hi : i∈maskSet m) :
    rimDegree m i.val≤1 := by
  rw [masks_exact] at member
  have verifies := (Finset.mem_filter.mp hi).2
  have all := (List.mem_filter.mp member).2
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 _ (List.mem_range.mpr i.isLt)
  simpa [verifies] using test

theorem rim_matches {n : Nat} (G : Graph n) (r : Rim G 7)
    (shorter : MissingShorterOdd G 7) (m : Nat) (eligible : m∈masks) :
    C5ArrangeMatching.UniqueNeighbour (relation G) ((maskSet m).map r.vertices) := by
  intro x hx y hy z hz xy xz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hz
  have degree := reports_degree eligible i hi
  rcases rimEdge G r shorter xy with rfl | rfl <;>
    rcases rimEdge G r shorter xz with rfl | rfl
  · rfl
  · have prev := (Finset.mem_filter.mp hj).2
    have next := (Finset.mem_filter.mp hl).2
    rw [val_prev] at prev
    rw [val_next] at next
    simp [rimDegree,prev,next] at degree
  · have prev := (Finset.mem_filter.mp hl).2
    have next := (Finset.mem_filter.mp hj).2
    rw [val_prev] at prev
    rw [val_next] at next
    simp [rimDegree,prev,next] at degree
  rfl

theorem free_of_zero {n : Nat} (G : Graph n) (r : Rim G 7)
    (shorter : MissingShorterOdd G 7) (m : Nat) {i : Fin 7}
    (zero : rimDegree m i.val=0) (j : Fin 7) (hj : j∈maskSet m) :
    ¬(relation G).Adj (r.vertices i) (r.vertices j) := by
  intro edge
  rcases rimEdge G r shorter edge with rfl | rfl
  · have present := (Finset.mem_filter.mp hj).2
    rw [val_prev] at present
    simp [rimDegree,present] at zero <;> omega
  have present := (Finset.mem_filter.mp hj).2
  rw [val_next] at present
  simp [rimDegree,present] at zero <;> omega

#print axioms rim_matches
#print axioms free_of_zero

end Erdos556External.C5SevenRimMaskGeometry

/-! Christian Hissibini, private. Assemble the actual vertices of
a matching certificate from a rim mask and one exterior shore. -/
namespace Erdos556External.C5MatchingAcrossRim

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13RimExterior C13ShortestOddRim
open C12ShortCircumference (relation)
open C5SevenRimGeometry C5SevenRimMaskGeometry C5SevenRimProfiles C5ArrangeMatching
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem join {n : Nat} (G : Graph n) (r : Rim G 7) (E : Exterior G r)
    (shorter : MissingShorterOdd G 7) (m : Nat) (eligible : m∈masks)
    (U : Finset (Fin (n-7)))
    (independent : ∀ x∈U,∀ y∈U,¬(relation E.graph).Adj x y)
    (oneRim : ∀ x∈U,∀ i∈maskSet m,∀ j∈maskSet m,
      i∈touches r (E.label x) → j∈touches r (E.label x) → i=j)
    (oneOut : ∀ i∈maskSet m,∀ x∈U,∀ y∈U,
      i∈touches r (E.label x) → i∈touches r (E.label y) → x=y)
    (free : ∀ i∈maskSet m,∀ x∈U,i∈touches r (E.label x) → rimDegree m i.val=0) :
    UniqueNeighbour (relation G) (((maskSet m).map r.vertices)∪(U.map E.label)) := by
  intro x hx y hy z hz xy xz
  rcases Finset.mem_union.mp hx with rimX | outX
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp rimX
    rcases Finset.mem_union.mp hy with rimY | outY <;>
      rcases Finset.mem_union.mp hz with rimZ | outZ
    · exact rim_matches G r shorter m eligible _ rimX _ rimY _ rimZ xy xz
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp rimY
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp outZ
      have mark : i∈touches r (E.label v) :=
        (touches_iff r _ _).mpr xz
      exact (free_of_zero G r shorter m (free i hi v hv mark) j hj xy).elim
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp outY
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp rimZ
      have mark : i∈touches r (E.label v) :=
        (touches_iff r _ _).mpr xy
      exact (free_of_zero G r shorter m (free i hi v hv mark) j hj xz).elim
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp outY
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp outZ
    exact congrArg E.label (oneOut i hi u hu v hv
      ((touches_iff r _ _).mpr xy) ((touches_iff r _ _).mpr xz))
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp outX
  rcases Finset.mem_union.mp hy with rimY | outY
  · rcases Finset.mem_union.mp hz with rimZ | outZ
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp rimY
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp rimZ
      exact congrArg r.vertices (oneRim w hw i hi j hj
        ((touches_iff r _ _).mpr ((relation G).symmetric xy))
        ((touches_iff r _ _).mpr ((relation G).symmetric xz)))
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp outZ
    exact (independent w hw v hv xz).elim
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp outY
  exact (independent w hw v hv xy).elim

theorem build {n : Nat} (G : Graph n) (r : Rim G 7) (E : Exterior G r)
    (shorter : MissingShorterOdd G 7) (m : Nat) (eligible : m∈masks)
    (shore plain : Finset (Fin (n-7))) (selected : Finset (Fin 7))
    (independent : ∀ x∈shore,∀ y∈shore,¬(relation E.graph).Adj x y)
    (plainSide : plain⊆shore) (freeSide : selected⊆maskSet m)
    (free : ∀ i∈selected,rimDegree m i.val=0)
    (noContact : ∀ x∈plain,∀ i∈maskSet m,i∉touches r (E.label x))
    (attain : ∀ i∈selected,∃ x∈shore,∀ j∈maskSet m,j∈touches r (E.label x) ↔ j=i)
    (nine : 9≤(maskSet m).card+plain.card+selected.card) :
    ∃ S : Finset (Fin n),S.card=9 ∧ UniqueNeighbour (relation G) S := by
  classical
  let f (i : selected) : Fin (n-7) := Classical.choose (attain i.val i.property)
  have onShore (i : selected) : f i∈shore := (Classical.choose_spec (attain i.val i.property)).1
  have representative (i : selected) (j : Fin 7) (hj : j∈maskSet m) :
      j∈touches r (E.label (f i)) ↔ j=i.val :=
    (Classical.choose_spec (attain i.val i.property)).2 j hj
  have distinct : Function.Injective f := by
    intro i j same
    apply Subtype.ext
    have mark := (representative i i.val (freeSide i.property)).mpr rfl
    rw [same] at mark
    exact (representative j i.val (freeSide i.property)).mp mark
  let extra := (Finset.univ : Finset selected).map ⟨f,distinct⟩
  let U := plain∪extra
  have extraSide : extra⊆shore := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact onShore i
  have Uside : U⊆shore := Finset.union_subset plainSide extraSide
  have separate : Disjoint plain extra := Finset.disjoint_left.mpr (by
    intro v hp he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact noContact _ hp _ (freeSide i.property)
      ((representative i i.val (freeSide i.property)).mpr rfl))
  have extraCount : extra.card=selected.card := by
    rw [Finset.card_map,Finset.card_univ,Fintype.card_coe]
  have chooseOne (i : Fin 7) (hi : i∈maskSet m)
      (x : Fin (n-7)) (hx : x∈U) (mark : i∈touches r (E.label x)) :
      ∃ u : selected,i=u.val ∧ x=f u := by
    rcases Finset.mem_union.mp hx with first | latter
    · exact (noContact x first i hi mark).elim
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp latter
    exact ⟨u,(representative u i hi).mp mark,rfl⟩
  have sameRim (x : Fin (n-7)) (hx : x∈U) (i : Fin 7) (hi : i∈maskSet m)
      (j : Fin 7) (hj : j∈maskSet m)
      (first : i∈touches r (E.label x)) (last : j∈touches r (E.label x)) : i=j := by
    obtain ⟨u,eq,same⟩ := chooseOne i hi x hx first
    rw [same] at last
    exact eq.trans ((representative u j hj).mp last).symm
  have sameOut (i : Fin 7) (hi : i∈maskSet m)
      (x : Fin (n-7)) (hx : x∈U) (y : Fin (n-7)) (hy : y∈U)
      (first : i∈touches r (E.label x)) (last : i∈touches r (E.label y)) : x=y := by
    obtain ⟨u,eq,atX⟩ := chooseOne i hi x hx first
    obtain ⟨v,other,atY⟩ := chooseOne i hi y hy last
    exact atX.trans ((congrArg f (Subtype.ext (eq.symm.trans other))).trans atY.symm)
  have freeHere (i : Fin 7) (hi : i∈maskSet m) (x : Fin (n-7)) (hx : x∈U)
      (touchesI : i∈touches r (E.label x)) : rimDegree m i.val=0 := by
    obtain ⟨u,equal,_⟩ := chooseOne i hi x hx touchesI
    rw [equal]
    exact free u.val u.property
  let combined := ((maskSet m).map r.vertices)∪(U.map E.label)
  have distinctBlocks : Disjoint ((maskSet m).map r.vertices) (U.map E.label) :=
    Finset.disjoint_left.mpr (by
      intro v before after
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp before
      obtain ⟨x,_,same⟩ := Finset.mem_map.mp after
      exact E.fresh x i same.symm)
  have adequate : 9≤combined.card := by
    change 9≤(((maskSet m).map r.vertices)∪(U.map E.label)).card
    rw [Finset.card_union_of_disjoint distinctBlocks,Finset.card_map,Finset.card_map]
    change 9≤(maskSet m).card+(plain∪extra).card
    rw [Finset.card_union_of_disjoint separate,extraCount]
    omega
  have knows := join G r E shorter m eligible U
    (fun x hx y hy=>independent x (Uside hx) y (Uside hy)) sameRim sameOut freeHere
  obtain ⟨S,inside,size⟩ := Finset.exists_subset_card_eq adequate
  exact ⟨S,size,fun x hx y hy z hz=>knows x (inside hx) y (inside hy) z (inside hz)⟩

#print axioms build

end Erdos556External.C5MatchingAcrossRim

/-! Christian Hissibini, private. Transfer the edge lower bound on
the actual exterior to the exact weighted multiplicity calculation. -/
namespace Erdos556External.C5SevenRimAccounting

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects C13BipartiteThreePath
open C5SevenRimProfiles C5SevenRimGeometry
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "accountRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

noncomputable def counts {V : Type} (S : Finset V) (tag : V→Fin 15) : List Nat :=
  (List.finRange 15).map (fun i=>(S.filter (fun x=>tag x=i)).card)

private theorem list_sum {a : Nat} (f : Fin a→Nat) :
    ((List.finRange a).map f).sum=∑ i,f i := by
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

private theorem count_weight {V : Type} (S : Finset V) (tag : V→Fin 15) (f : Fin 15→Nat) :
    (∑ i,(S.filter (fun x=>tag x=i)).card*f i)=∑ x∈S,f (tag x) := by
  classical
  have term (i : Fin 15) :
      (S.filter (fun x=>tag x=i)).card*f i=∑ x∈S.filter (fun x=>tag x=i),f i := by
    rw [Finset.sum_const,Nat.nsmul_eq_mul]
  simp_rw [term,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (tag x)]
  · simp
  · intro j _ different
    simp [Ne.symm different]
  simp

theorem counts_sum {V : Type} (S : Finset V) (tag : V→Fin 15) : (counts S tag).sum=S.card := by
  classical
  unfold counts
  rw [list_sum]
  simpa using count_weight S tag (fun _=>1)

private theorem labels_eq : labels=(List.finRange 15).map typeMask := by decide +kernel

private theorem masks_have_pop : ∀ i : Fin 15,(maskSet (typeMask i)).card=pop (typeMask i) := by
  decide +kernel

private theorem zipMap {a b c : Type} (L : List a) (f : a→b) (g : a→c) :
    (L.map f).zip (L.map g)=L.map (fun t=>(f t,g t)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.zip,ih]

private theorem weightedMap {a : Type} (L : List a) (f g : a→Nat) :
    weighted (L.map f) (L.map g)=(L.map (fun t=>f t*g t)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change f x*g x+weighted (xs.map f) (xs.map g)=f x*g x+(xs.map (fun t=>f t*g t)).sum
    rw [ih]

private theorem filterMapSum {a b : Type} (L : List a) (f : a→b) (select : b→Bool) (price : b→Nat) :
    (((L.map f).filter select).map price).sum=
      (L.map (fun t=>if select (f t) then price (f t) else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hx : select (f x) <;> simp [hx,ih]

private theorem contacts_eq {V : Type} (S : Finset V) (tag : V→Fin 15) :
    contacts (counts S tag)=∑ x∈S,pop (typeMask (tag x)) := by
  classical
  unfold contacts counts
  rw [labels_eq,zipMap,List.map_map,list_sum]
  simp only [Function.comp_apply]
  have same (i : Fin 15) :
      pop (typeMask i)*(S.filter (fun x=>tag x=i)).card=
        (S.filter (fun x=>tag x=i)).card*pop (typeMask i) := Nat.mul_comm _ _
  simp only [same]
  exact count_weight S tag (fun i=>pop (typeMask i))

private theorem compatible_eq {V : Type} (S : Finset V) (tag : V→Fin 15) (mask : Nat) :
    compatible (counts S tag) mask=∑ x∈S,if fit (typeMask (tag x)) mask then 1 else 0 := by
  classical
  unfold compatible counts
  rw [labels_eq,zipMap,filterMapSum,list_sum]
  let f (i : Fin 15) := if fit (typeMask i) mask then 1 else 0
  have term (i : Fin 15) : (if fit (typeMask i) mask then (S.filter (fun x=>tag x=i)).card else 0)=
      (S.filter (fun x=>tag x=i)).card*f i := by
    cases h : fit (typeMask i) mask <;> simp [f,h]
  simp only [term]
  exact count_weight S tag f

theorem edge_budget {n : Nat} (G : Graph n) (r : Rim G 7) (E : Exterior G r)
    (shorter : MissingShorterOdd G 7) (dense : 46≤G.edgeCount)
    (total : G.edgeCount≤7+(∑ i,E.contact i)+E.graph.edgeCount)
    (part : Fin (n-7)→Bool) (proper : ∀ a b,(relation E.graph).Adj a b→part a≠part b)
    (c : Bool) (tag : Fin (n-7)→Fin 15)
    (labelled : ∀ x,touches r (E.label x)=maskSet (typeMask (tag x))) :
    let A := counts (side part c) tag
    let B := counts (side part (!c)) tag
    39≤contacts A+weighted (allWeights A) B := by
  classical
  let H := relation E.graph
  let A := side part c
  let B := side part (!c)
  let L := counts A tag
  let R := counts B tag
  let f (v : Fin (n-7)) := pop (typeMask (tag v))
  have actualWeight (x : Fin (n-7)) : E.contact x=f x := by
    change (touches r (E.label x)).card=_
    rw [labelled]
    exact masks_have_pop _
  have contactSum : (∑ x,E.contact x)=contacts L+contacts R := by
    simp only [actualWeight]
    rw [contacts_eq,contacts_eq]
    have disjoint : Disjoint A B := Finset.disjoint_left.mpr (by
      intro v a b
      have equal := ((member part c v).mp a).symm.trans ((member part (!c) v).mp b)
      cases c <;> cases equal)
    have covers : A∪B=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      by_cases equal : part x=c
      · exact Finset.mem_union_left _ ((member part c x).mpr equal)
      have flip (a b : Bool) (h : a≠b) : a= !b := by cases a <;> cases b <;> simp_all
      exact Finset.mem_union_right _ ((member part (!c) x).mpr (flip _ _ equal))
    rw [←Finset.sum_union disjoint,covers]
  have upperRow (y : Fin (n-7)) : H.degreeIn (sideList part c) y≤compatible L (typeMask (tag y)) := by
    let T := A.filter (fun x=>fit (typeMask (tag x)) (typeMask (tag y)))
    have subset : neighbors H part (!c) y⊆T := by
      intro x member
      obtain ⟨sideX,adjacent⟩ := neighbors_spec.mp member
      refine Finset.mem_filter.mpr ⟨?_,physical_fit G r E shorter (labelled x) (labelled y) (H.symmetric adjacent)⟩
      simpa only [Bool.not_not] using sideX
    have rows := Finset.card_le_card subset
    rw [neighbors_card,Bool.not_not] at rows
    rw [compatible_eq]
    have sum : T.card=∑ x∈A,if fit (typeMask (tag x)) (typeMask (tag y)) then 1 else 0 := by
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [sum] at rows
    exact rows
  have graphSum : H.edgeCount=∑ y∈B,H.degreeIn (sideList part c) y := by
    have rowSum := Finset.sum_congr (s₁:=B) rfl (fun y _=>
      (accountRow% Erdos556External.C13BipartiteDefects.row_total) H part (!c) y)
    rw [Bool.not_not,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at rowSum
    have all := oriented H part proper (!c)
    rw [Bool.not_not] at all
    change (∑ y∈B,H.degreeIn (sideList part c) y)+(∑ y∈B,(defects H part (!c) y).card)=B.card*A.card at rowSum
    change H.edgeCount+(∑ y∈B,(defects H part (!c) y).card)=B.card*A.card at all
    omega
  have physicalEdges : H.edgeCount≤∑ y∈B,compatible L (typeMask (tag y)) := by
    rw [graphSum]
    exact Finset.sum_le_sum (fun y _=>upperRow y)
  have countAll : weighted (allWeights L) R=
      contacts R+(∑ y∈B,compatible L (typeMask (tag y))) := by
    rw [contacts_eq]
    unfold allWeights R counts
    rw [labels_eq,List.map_map,weightedMap,list_sum]
    simp only [Function.comp_apply,Nat.add_mul,Finset.sum_add_distrib]
    simp only [Nat.mul_comm (pop _),Nat.mul_comm (compatible _ _),count_weight]
  have eq : H.edgeCount=E.graph.edgeCount := edge_count _
  change 39≤contacts L+weighted (allWeights L) R
  omega

#print axioms edge_budget

end Erdos556External.C5SevenRimAccounting

/-! Christian Hissibini, private. Decode a true numerical
certificate into the real vertices of a nine-vertex induced matching. -/
namespace Erdos556External.C5SevenRimDecode

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C5SevenRimProfiles C5SevenRimGeometry C5SevenRimAccounting
open C5ArrangeMatching
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem pop_card (m : Nat) : (maskSet m).card=pop m := by
  classical
  have positionsEq : positions=(List.finRange 7).map Fin.val := by decide +kernel
  let steps := (List.finRange 7).filter (fun i=>m.testBit i.val)
  have same : steps.toFinset=maskSet m := by
    ext x
    simp [steps,maskSet]
  have countFilter {a b : Type} (L : List a) (f : a→b) (p : b→Bool) :
      ((L.map f).filter p).length=(L.filter (p ∘ f)).length := by
    induction L with
    | nil => rfl
    | cons x xs ih => cases truth : p (f x) <;> simp [truth,ih]
  rw [←same,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  unfold pop
  rw [positionsEq,countFilter]
  rfl

private theorem freeExact : ∀ (m : Fin 128) (i : Fin 7),
    (free m.val).testBit i.val=true ↔ i∈maskSet m.val ∧ rimDegree m.val i.val=0 := by
  decide +kernel

private theorem fold_or_bit {T : Type} (step : T→Nat) (L : List T) (v i : Nat)
    (hit : (L.foldl (fun a x=>a ||| step x) v).testBit i=true) :
    v.testBit i=true ∨ ∃ x∈L,(step x).testBit i=true := by
  induction L generalizing v with
  | nil => exact .inl hit
  | cons x tail ih =>
    have progress := ih (v ||| step x) hit
    rcases progress with head | rest
    · rw [Nat.testBit_or] at head
      rcases Bool.or_eq_true_iff.mp head with old | fresh
      · exact .inl old
      exact .inr ⟨x,List.mem_cons_self, fresh⟩
    obtain ⟨y,hy,w⟩ := rest
    exact .inr ⟨y,List.mem_cons_of_mem _ hy,w⟩

private theorem labels_eq : labels=(List.finRange 15).map typeMask := by decide +kernel

private theorem zip_count {V : Type} (S : Finset V) (tag : V→Fin 15) :
    labels.zip (counts S tag)=
      (List.finRange 15).map (fun i=>(typeMask i,(S.filter (fun x=>tag x=i)).card)) := by
  classical
  rw [labels_eq]
  unfold counts
  have zip {a b c : Type} (L : List a) (f : a→b) (g : a→c) :
      (L.map f).zip (L.map g)=L.map (fun i=>(f i,g i)) := by
    induction L with
    | nil => rfl
    | cons x xs ih => simp [List.zip,ih]
  exact zip _ _ _

private theorem sumGood {V : Type} (S : Finset V) (tag : V→Fin 15) (p : Fin 15→Bool) :
    (((List.finRange 15).map (fun i=>if p i then (S.filter (fun x=>tag x=i)).card else 0)).sum)=
      (S.filter (fun x=>p (tag x))).card := by
  classical
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have term (i : Fin 15) : (if p i then (S.filter (fun x=>tag x=i)).card else 0)=
      ∑ x∈S,(if tag x=i then if p i then 1 else 0 else 0) := by
    rw [←Finset.sum_filter]
    by_cases flag : p i=true
    · simp only [flag,if_true,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    simp [flag]
  simp_rw [term]
  rw [Finset.sum_comm,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (tag x)]
  · simp
  · intro j _ different
    simp [Ne.symm different]
  simp

theorem matching (n : Nat) (G : Graph n) (r : Rim G 7) (E : Exterior G r)
    (shorter : MissingShorterOdd G 7) (U : Finset (Fin (n-7)))
    (stable : ∀ x∈U,∀ y∈U,¬(relation E.graph).Adj x y)
    (tag : Fin (n-7)→Fin 15)
    (labelled : ∀ x,touches r (E.label x)=maskSet (typeMask (tag x)))
    (certificate : matchOnShore (counts U tag)=true) :
    ∃ S : Finset (Fin n),S.card=9 ∧ UniqueNeighbour (relation G) S := by
  classical
  obtain ⟨m,inMasks,hit⟩ := List.any_eq_true.mp certificate
  let rows := counts U tag
  let S := maskSet m
  let plain := U.filter (fun x=>(m &&& typeMask (tag x))==0)
  let selected := maskSet (representatives m rows)
  have bounded : m<128 := by
    have member := inMasks
    rw [masks_exact] at member
    exact List.mem_range.mp (List.mem_filter.mp member).1
  have good (i : Fin 7) (hi : i∈selected) :
      i∈S ∧ rimDegree m i.val=0 ∧
        ∃ x∈U,∀ j∈S,j∈touches r (E.label x) ↔ j=i := by
    have has := (Finset.mem_filter.mp hi).2
    obtain ⟨pair,found,positive⟩ := (fold_or_bit (fun p : Nat×Nat=>free m &&& p.1) _ 0 i.val has).resolve_left (by simp)
    rw [Nat.testBit_and,Bool.and_eq_true_iff] at positive
    have rimFree := (freeExact ⟨m,bounded⟩ i).mp positive.1
    have exactPair := (List.mem_filter.mp found).1
    rw [zip_count U tag] at exactPair
    obtain ⟨k,_,atK⟩ := List.mem_map.mp exactPair
    obtain rfl := atK
    have filtered := (List.mem_filter.mp found).2
    obtain ⟨rowPositive,one⟩ := Bool.and_eq_true_iff.mp filtered
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (of_decide_eq_true rowPositive)
    obtain ⟨xIn,xTag⟩ := Finset.mem_filter.mp hx
    refine ⟨rimFree.1,rimFree.2,x,xIn,?_⟩
    have exactlyOne : (maskSet (m &&& typeMask k)).card=1 :=
      (pop_card _).trans (of_decide_eq_true one)
    have chosen : i∈maskSet (m &&& typeMask k) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Nat.testBit_and,Bool.and_eq_true_iff]
      exact ⟨(Finset.mem_filter.mp rimFree.1).2,positive.2⟩
    have only : maskSet (m &&& typeMask k)={i} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr chosen) (by
        rw [Finset.card_singleton,exactlyOne])
    intro j hj
    rw [labelled,xTag]
    constructor
    · intro hjBlue
      have combined : j∈maskSet (m &&& typeMask k) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [Nat.testBit_and,Bool.and_eq_true_iff]
        exact ⟨(Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp hjBlue).2⟩
      rwa [only,Finset.mem_singleton] at combined
    intro eq
    subst j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,positive.2⟩
  have plainCount : harmless m rows=plain.card := by
    unfold harmless rows
    rw [zip_count U tag]
    have sum : (((List.finRange 15).map (fun i=>(typeMask i,(U.filter (fun x=>tag x=i)).card))).filter
      (fun p=> (m &&& p.1)==0)).map Prod.snd =
      (((List.finRange 15).filter (fun i=>(m &&& typeMask i)==0)).map
        (fun i=>(U.filter (fun x=>tag x=i)).card)) := by
      simp only [List.filter_map,List.map_map,Function.comp_def]
    rw [sum]
    have general (L : List (Fin 15)) :
        (((L.filter (fun i=>(m &&& typeMask i)==0)).map (fun i=>(U.filter (fun x=>tag x=i)).card)).sum)=
          (L.map (fun i=>if (m &&& typeMask i)==0 then (U.filter (fun x=>tag x=i)).card else 0)).sum := by
      induction L with
      | nil => rfl
      | cons i is ih =>
        cases h : ((m &&& typeMask i)==0) <;>
          simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons,ih,Nat.zero_add]
    rw [general]
    exact sumGood U tag _
  have plainAvoids (x : Fin (n-7)) (hx : x∈plain) (i : Fin 7) (hi : i∈S) :
      i∉touches r (E.label x) := by
    intro marked
    have zero := (Finset.mem_filter.mp hx).2
    have zeroEq : (m &&& typeMask (tag x))=0 := beq_iff_eq.mp zero
    rw [labelled] at marked
    have collision : (m &&& typeMask (tag x)).testBit i.val=true := by
      rw [Nat.testBit_and,Bool.and_eq_true_iff]
      exact ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp marked).2⟩
    simp [zeroEq] at collision
  have enough : 9≤S.card+plain.card+selected.card := by
    have depth : 9≤pop m+harmless m rows+pop (representatives m rows) := of_decide_eq_true hit
    rw [←pop_card m,plainCount,←pop_card (representatives m rows)] at depth
    exact depth
  exact C5MatchingAcrossRim.build G r E shorter m inMasks U plain selected stable (Finset.filter_subset _ _)
    (fun i hi=>(good i hi).1) (fun i hi=>(good i hi).2.1) plainAvoids (fun i hi=>(good i hi).2.2) enough

#print axioms matching

end Erdos556External.C5SevenRimDecode

/-! Christian Hissibini, private. The geometric and reflected
parts of the seven-rim exclusion meet on the actual exterior cut. -/
namespace Erdos556External.C5SevenRimRoot

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior C13BipartiteDefects
open C12ShortCircumference (relation)
open C5ArrangeMatching C5SevenRimProfiles C5SevenRimGeometry C5SevenRimAccounting
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

def AllBudgets : Prop := ∀ (a : Nat), 3≤a → a≤5 → ∀ A B : List Nat,
    A.length=15 → B.length=15 → A.sum=a → B.sum=10-a →
    39≤contacts A+weighted (allWeights A) B → matchOnShore A=true ∨ matchOnShore B=true

theorem excludes (check : AllBudgets) (G : Graph 17) (r : Rim G 7) (E : Exterior G r)
    (shorter : MissingShorterOdd G 7) (dense : 46≤G.edgeCount)
    (whole : G.edgeCount≤7+(∑ i,E.contact i)+E.graph.edgeCount)
    (part : Fin 10→Bool) (proper : ∀ i j,(relation E.graph).Adj i j→part i≠part j)
    (sides : ∀ c : Bool,3≤(side part c).card ∧ (side part c).card≤7)
    (noMatching : ∀ S : Finset (Fin 17),S.card=9 → ¬UniqueNeighbour (relation G) S) :
    False := by
  classical
  obtain ⟨c,cap⟩ : ∃ c : Bool,(side part c).card≤5 := by
    have split := size_sum part false
    change (side part false).card+(side part true).card=10 at split
    by_cases first : (side part false).card≤5
    · exact ⟨false,first⟩
    exact ⟨true,by omega⟩
  let tag (x : Fin 10) := Classical.choose (physical_type G r E shorter x)
  have typed (x : Fin 10) : touches r (E.label x)=maskSet (typeMask (tag x)) :=
    Classical.choose_spec (physical_type G r E shorter x)
  let A := counts (side part c) tag
  let B := counts (side part (!c)) tag
  let a := (side part c).card
  have massA : A.sum=a := counts_sum _ _
  have massB : B.sum=10-a := by
    have summary := size_sum part c
    rw [counts_sum]
    change (side part (!c)).card=10-a
    omega
  have sizeA : A.length=15 := by simp [A,counts]
  have sizeB : B.length=15 := by simp [B,counts]
  have price : 39≤contacts A+weighted (allWeights A) B :=
    edge_budget G r E shorter dense whole part proper c tag typed
  have chosen := check a (sides c).1 cap A B sizeA sizeB massA massB price
  rcases chosen with one | two
  · obtain ⟨S,size,matching⟩ := C5SevenRimDecode.matching 17 G r E shorter (side part c)
        (independent (relation E.graph) part proper c) tag typed one
    exact noMatching S size matching
  obtain ⟨S,size,matching⟩ := C5SevenRimDecode.matching 17 G r E shorter (side part (!c))
    (independent (relation E.graph) part proper (!c)) tag typed two
  exact noMatching S size matching

#print axioms excludes

end Erdos556External.C5SevenRimRoot

/-! Christian Hissibini, private. The restrictions on one, two
and three edges of an actual path outside a red triangle when a
pentagon is forbidden. -/
namespace Erdos556External.C5TriangleAttachments

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

private theorem longArc : ∀ a b : Fin 3,a≠b→cycleStep a 2=b ∨ cycleStep b 2=a := by
  decide +kernel

private theorem shortArc : ∀ a b : Fin 3,a≠b→cycleStep a 1=b ∨ cycleStep b 1=a := by
  decide +kernel

private theorem unitArc : ∀ a : Fin 3,cycleStep a 0=a := by decide +kernel

theorem no_edge_distinct {n : Nat} (G : Graph n) (r : Rim G 3) (E : Exterior G r)
    (avoid : ¬G.ContainsCycle 5) {x y : Fin (n-3)} {a b : Fin 3}
    (xAt : a∈touches r (E.label x)) (yAt : b∈touches r (E.label y))
    (unequal : a≠b) : ¬(relation E.graph).Adj x y := by
  intro edge
  have physical : G.adj (E.label x) (E.label y)=true := edge
  have apart : E.label x≠E.label y := by
    intro same
    rw [same,G.loopless] at physical
    cases physical
  rcases longArc a b unequal with forward | back
  · exact avoid (addTwo G r (by decide : 2<3) (E.label y) (E.label x)
      (E.fresh y) (E.fresh x) apart.symm ((G.symm _ _).trans physical) a xAt (forward.symm ▸ yAt))
  exact avoid (addTwo G r (by decide : 2<3) (E.label x) (E.label y)
    (E.fresh x) (E.fresh y) apart physical b yAt (back.symm ▸ xAt))

theorem no_two_distinct {n : Nat} (G : Graph n) (r : Rim G 3) (E : Exterior G r)
    (avoid : ¬G.ContainsCycle 5) {x y : Fin (n-3)} {a b : Fin 3}
    (xAt : a∈touches r (E.label x)) (yAt : b∈touches r (E.label y)) (unequal : a≠b) :
    ¬Nonempty ((relation E.graph).SimplePath 2 x y) := by
  rintro ⟨P⟩
  rcases shortArc a b unequal with forward | back
  · exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=1) (by decide) a
      P.reverse (forward.symm ▸ yAt) xAt)
  exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=1) (by decide) b
    P (back.symm ▸ xAt) yAt)

theorem no_three_same {n : Nat} (G : Graph n) (r : Rim G 3) (E : Exterior G r)
    (avoid : ¬G.ContainsCycle 5) {x y : Fin (n-3)} {a : Fin 3}
    (xAt : a∈touches r (E.label x)) (yAt : a∈touches r (E.label y)) :
    ¬Nonempty ((relation E.graph).SimplePath 3 x y) := by
  rintro ⟨P⟩
  exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=0) (by decide) a
    P ((unitArc a).symm ▸ xAt) yAt)

#print axioms no_edge_distinct
#print axioms no_two_distinct
#print axioms no_three_same

end Erdos556External.C5TriangleAttachments

/-! Christian Hissibini, private. The dense saturated graph in
the C5 reduction is the graph of the actual recoloured edges. -/
namespace Erdos556External.C5ActualColourBranches

open Erdos556
open C12ShortCircumference (relation edge_count)
open C12RostaFrame C13RimExterior C13ShortestOddRim C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private theorem sameDecision (p q : Prop) [Decidable p] [Decidable q] (same : p↔q) :
    decide p=decide q := by
  by_cases yes : p
  · simp [yes,same.mp yes]
  have no : ¬q := fun h=>yes (same.mpr h)
  simp [yes,no]

noncomputable def booleanView {n : Nat} (H : RamseyC9.Graph n) : RamseyC12.Graph n := by
  classical
  exact { adj := fun a b=>decide (H.Adj a b)
          symm := fun a b=> sameDecision (H.Adj a b) (H.Adj b a) ⟨H.symmetric,H.symmetric⟩
          loopless := fun a=>decide_eq_false_iff_not.mpr (H.loopless a) }

theorem adj_view {n : Nat} (H : RamseyC9.Graph n) (a b : Fin n) :
    (relation (booleanView H)).Adj a b ↔ H.Adj a b := by
  simp [booleanView,relation]

theorem count_view {n : Nat} (H : RamseyC9.Graph n) : (booleanView H).edgeCount=H.edgeCount := by
  rw [←edge_count]
  classical
  unfold RamseyC9.Graph.edgeCount
  apply List.countP_congr
  intro e _
  rw [sameDecision _ _ (adj_view H e.1 e.2)]

theorem recruit (colour : EdgeColouring 17) (symmetric : ∀ a b,colour a b=colour b a)
    (avoid : ¬MonochromaticCycle 5 colour) :
    ∃ filled : EdgeColouring 17,∃ sym : ∀ a b,filled a b=filled b a,∃ c : Fin 3,
      ¬MonochromaticCycle 5 filled ∧
      let G := booleanView (RamseyC9.colourGraph filled sym c)
      46≤G.edgeCount ∧ ¬G.ContainsCycle 5 ∧
      (Nonempty (Rim G 3) ∨
        ∃ r : Rim G 7,∃ E : Exterior G r,∃ part : Fin 10→Bool,
          MissingShorterOdd G 7 ∧ 19≤E.graph.edgeCount ∧
            G.edgeCount≤7+(∑ i,E.contact i)+E.graph.edgeCount ∧
            (∀ x y,(relation E.graph).Adj x y→part x≠part y) ∧
            (∀ c : Bool,3≤(side part c).card ∧ (side part c).card≤7)) := by
  obtain ⟨filled,sym,c,noMono,dense,_,odd⟩ := C5NineMatchingGraph.recruit colour symmetric avoid
  let H := RamseyC9.colourGraph filled sym c
  let G := booleanView H
  have edges : 46≤G.edgeCount := (count_view H).symm ▸ dense
  have nonBip : ¬(relation G).Bipartite := by
    rintro ⟨part,proper⟩
    exact odd ⟨part,fun i j actual=>proper i j ((adj_view H i j).mpr actual)⟩
  have noFive : ¬G.ContainsCycle 5 := by
    rintro ⟨v,injective,cycle⟩
    exact noMono ⟨v,injective,c,fun i=>((adj_view H _ _).mp (cycle i (Erdos556.next i) rfl)).2⟩
  exact ⟨filled,sym,c,noMono,edges,noFive,C5DenseShortestOdd.classify G edges nonBip noFive⟩

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C5ActualColourBranches

/-! Christian Hissibini, private. Consume the actual two-colour
certificate on a nine-vertex induced matching in any chosen colour. -/
namespace Erdos556External.C5NoNineMatchingInColour

open Erdos556 RamseyC9
set_option autoImplicit false

theorem excludes {n : Nat} (colour : Erdos556.EdgeColouring n)
    (symmetric : ∀ a b,colour a b=colour b a)
    (avoid : ¬MonochromaticCycle 5 colour) (c : Fin 3)
    (S : Finset (Fin n)) (size : S.card=9) :
    ¬C5ArrangeMatching.UniqueNeighbour (colourGraph colour symmetric c) S := by
  intro matching
  obtain ⟨f,distinct,_,missing⟩ :=
    C5ArrangeMatching.label (colourGraph colour symmetric c) S size matching
  obtain ⟨a,b,offset,edge⟩ :=
    C5MatchingReduction.matching_view_hits_colour C5NineMatchingProof.two_colour_bound
      colour symmetric avoid c f distinct
  change a.val/2≠b.val/2 at offset
  have different : f a≠f b := fun eq=>offset
    (congrArg (fun j : Fin 9=>j.val/2) (distinct eq))
  exact missing a b offset ⟨different,edge⟩

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C5NoNineMatchingInColour
