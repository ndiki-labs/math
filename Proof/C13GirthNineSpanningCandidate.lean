module
public meta import Lean.PrivateName
import all C13BipartiteThreePath
import Mathlib.Data.Fin.Tuple.Basic
import Lean
import all C13GirthNineAnchors
import all C13DefectPacking
import all C13GirthNineExterior
import all C13NineRimNumbers
import all C13BipartiteFivePath
import all C13BipartiteThreePathVariable
import all C13ZeroNine

/-! Christian Hissibini, private. Construct a simple path from ordered
shore vertices and enough available common neighbours for each gap. -/
namespace Erdos556External.C13FreshCommonNeighbours

open RamseyC9 C13BipartiteDefects
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem pick {V : Type} [DecidableEq V] (k : Nat)
    (choices : Fin k→Finset V) (room : ∀ i,i.val<(choices i).card) :
    ∃ f : Fin k→V,Function.Injective f ∧ ∀ i,f i∈choices i := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f,injective,inside⟩ := ih (fun i=>choices i.castSucc)
      (fun i=>room i.castSucc)
    let used := Finset.univ.image f
    have size : used.card=k := by
      rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
    have atLast := room (Fin.last k)
    have existsNew : (choices (Fin.last k) \ used).Nonempty := by
      by_contra! empty
      have contained : choices (Fin.last k)⊆used := by
        intro v hv
        by_contra he
        exact Finset.notMem_empty v (empty ▸ Finset.mem_sdiff.mpr ⟨hv,he⟩)
      have cap := Finset.card_le_card contained
      change k<(choices (Fin.last k)).card at atLast
      omega
    obtain ⟨v,hv⟩ := existsNew
    obtain ⟨valid,fresh⟩ := Finset.mem_sdiff.mp hv
    let g : Fin (k+1)→V := Fin.snoc (α := fun _=>V) f v
    have noOld (i : Fin k) : f i≠v := by
      intro eq
      exact fresh (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
    refine ⟨g,?_,?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun i=>?_) a
      · refine Fin.lastCases (fun _=>rfl) (fun j=>?_) b
        intro eq
        exact (noOld j (by simpa [g] using eq.symm)).elim
      refine Fin.lastCases ?_ (fun j=>?_) b
      · intro eq
        exact (noOld i (by simpa [g] using eq)).elim
      intro eq
      exact congrArg Fin.castSucc (injective (by simpa [g] using eq))
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa [g] using valid
    simpa [g] using inside j

theorem even_path {n k : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (a : Fin (k+1)→Fin n) (once : Function.Injective a)
    (shore : ∀ i,a i∈side part c) (choices : Fin k→Finset (Fin n))
    (room : ∀ i,i.val<(choices i).card)
    (opposite : ∀ i v,v∈choices i → v∈side part (!c))
    (links : ∀ i v,v∈choices i → G.Adj (a i.castSucc) v ∧ G.Adj v (a i.succ)) :
    ∃ P : G.SimplePath (2*k) (a 0) (a (Fin.last k)),
      ∀ i, P.vertex i∈Set.range a ∨ ∃ j,P.vertex i∈choices j := by
  classical
  obtain ⟨b,distinct,chosen⟩ := pick k choices room
  let labels : Fin (2*k+1)→Fin n := fun i=>
    if even : i.val%2=0 then a ⟨i.val/2,by have := i.isLt;omega⟩
    else b ⟨i.val/2,by have := i.isLt;omega⟩
  have aAt (i : Fin (2*k+1)) (even : i.val%2=0) :
      labels i=a ⟨i.val/2,by have := i.isLt;omega⟩ := dif_pos even
  have bAt (i : Fin (2*k+1)) (odd : i.val%2≠0) :
      labels i=b ⟨i.val/2,by have := i.isLt;omega⟩ := dif_neg odd
  have apart (i : Fin (k+1)) (j : Fin k) : a i≠b j := by
    intro eq
    have left := (member part c _).mp (shore i)
    have right := (member part (!c) _).mp (opposite j _ (chosen j))
    rw [eq] at left
    have no := left.symm.trans right
    cases c <;> cases no
  have unique : Function.Injective labels := by
    intro i j eq
    by_cases iEven : i.val%2=0 <;> by_cases jEven : j.val%2=0
    · rw [aAt i iEven,aAt j jEven] at eq
      have vals := congrArg Fin.val (once eq)
      apply Fin.ext
      change i.val/2=j.val/2 at vals
      omega
    · rw [aAt i iEven,bAt j jEven] at eq
      exact (apart _ _ eq).elim
    · rw [bAt i iEven,aAt j jEven] at eq
      exact (apart _ _ eq.symm).elim
    rw [bAt i iEven,bAt j jEven] at eq
    have vals := congrArg Fin.val (distinct eq)
    apply Fin.ext
    change i.val/2=j.val/2 at vals
    omega
  have first : labels 0=a 0 := by
    rw [aAt 0 (by change 0%2=0; decide)]
    congr 1
    apply Fin.ext
    exact Nat.zero_div 2
  have last : labels (Fin.last (2*k))=a (Fin.last k) := by
    rw [aAt _ (by change (2*k)%2=0;omega)]
    congr 1
    apply Fin.ext
    change (2*k)/2=k
    omega
  have consecutive (i : Fin (2*k)) : G.Adj (labels i.castSucc) (labels i.succ) := by
    let j : Fin k := ⟨i.val/2,by have := i.isLt;omega⟩
    have uses := links j _ (chosen j)
    by_cases parity : i.val%2=0
    · have same : ⟨(i.val+1)/2,by have := i.isLt;omega⟩ = j := by
        apply Fin.ext
        change (i.val+1)/2=i.val/2
        omega
      rw [aAt _ parity,bAt _ (by change (i.val+1)%2≠0;omega)]
      change G.Adj (a j.castSucc) (b ⟨(i.val+1)/2,_⟩)
      rw [same]
      exact uses.1
    have next : (⟨(i.val+1)/2,by have := i.isLt;omega⟩ : Fin (k+1))=j.succ := by
      apply Fin.ext
      change (i.val+1)/2=i.val/2+1
      omega
    rw [bAt _ parity,aAt _ (by change (i.val+1)%2=0;omega)]
    change G.Adj (b j) (a ⟨(i.val+1)/2,_⟩)
    rw [next]
    exact uses.2
  refine ⟨⟨labels,unique,first,last,consecutive⟩,?_⟩
  intro i
  change labels i∈Set.range a ∨ ∃ j,labels i∈choices j
  by_cases parity : i.val%2=0
  · exact .inl ⟨_,(aAt _ parity).symm⟩
  refine .inr ⟨⟨i.val/2,by have := i.isLt;omega⟩,?_⟩
  rw [bAt _ parity]
  exact chosen _

theorem odd_path {n k : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (a : Fin (k+1)→Fin n) (once : Function.Injective a)
    (shore : ∀ i,a i∈side part c) (y : Fin n) (yShore : y∈side part (!c))
    (lastEdge : G.Adj (a (Fin.last k)) y)
    (choices : Fin k→Finset (Fin n)) (room : ∀ i,i.val<(choices i).card)
    (opposite : ∀ i v,v∈choices i → v∈side part (!c))
    (reserve : ∀ i,y∉choices i)
    (links : ∀ i v,v∈choices i → G.Adj (a i.castSucc) v ∧ G.Adj v (a i.succ)) :
    Nonempty (G.SimplePath (2*k+1) (a 0) y) := by
  obtain ⟨P,known⟩ := even_path G part c a once shore choices room opposite links
  have fresh (i : Fin (2*k+1)) : P.vertex i≠y := by
    intro eq
    rcases known i with ⟨j,h⟩ | ⟨j,h⟩
    · have left := (member part c _).mp (shore j)
      have right := (member part (!c) _).mp yShore
      rw [h,eq] at left
      have conflict := left.symm.trans right
      cases c <;> cases conflict
    exact reserve j (eq ▸ h)
  exact ⟨P.snoc y fresh lastEdge⟩

theorem commonNeighbours {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (x z y : Fin n) :
    G.degreeIn (sideList part (!c)) x + G.degreeIn (sideList part (!c)) z ≤
      (side part (!c)).card+(((C13BipartiteThreePath.neighbors G part c x)∩
        (C13BipartiteThreePath.neighbors G part c z)).erase y).card+1 := by
  classical
  let X := C13BipartiteThreePath.neighbors G part c x
  let Z := C13BipartiteThreePath.neighbors G part c z
  have fits : X∪Z⊆side part (!c) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hx | hz
    · exact (C13BipartiteThreePath.neighbors_spec.mp hx).1
    exact (C13BipartiteThreePath.neighbors_spec.mp hz).1
  have cap := Finset.card_le_card fits
  have sum := Finset.card_union_add_card_inter X Z
  have left := C13BipartiteThreePath.neighbors_card G part c x
  have right := C13BipartiteThreePath.neighbors_card G part c z
  change X.card=_ at left
  change Z.card=_ at right
  have loss : (X∩Z).card≤((X∩Z).erase y).card+1 := by
    by_cases hy : y∈X∩Z
    · rw [Finset.card_erase_of_mem hy]
      omega
    rw [Finset.erase_eq_of_notMem hy]
    omega
  change _ ≤ _+((X∩Z).erase y).card+1
  omega

theorem odd_path_from_degrees {n k : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (a : Fin (k+1)→Fin n) (once : Function.Injective a)
    (shore : ∀ i,a i∈side part c) (y : Fin n) (yShore : y∈side part (!c))
    (lastEdge : G.Adj (a (Fin.last k)) y)
    (reserve : ∀ i : Fin k,(side part (!c)).card+i.val+2≤
      G.degreeIn (sideList part (!c)) (a i.castSucc)+G.degreeIn (sideList part (!c)) (a i.succ)) :
    Nonempty (G.SimplePath (2*k+1) (a 0) y) := by
  classical
  let choices (i : Fin k) := ((C13BipartiteThreePath.neighbors G part c (a i.castSucc))∩
    (C13BipartiteThreePath.neighbors G part c (a i.succ))).erase y
  have room (i : Fin k) : i.val<(choices i).card := by
    have count := commonNeighbours G part c (a i.castSucc) (a i.succ) y
    change _ ≤ (side part (!c)).card+(choices i).card+1 at count
    have gap := reserve i
    omega
  have memberEdges (i : Fin k) (v : Fin n) (hv : v∈choices i) :
      (v∈side part (!c) ∧ G.Adj (a i.castSucc) v) ∧ G.Adj v (a i.succ) := by
    obtain ⟨left,right⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hv).2
    exact ⟨C13BipartiteThreePath.neighbors_spec.mp left,
      G.symmetric (C13BipartiteThreePath.neighbors_spec.mp right).2⟩
  exact odd_path G part c a once shore y yShore lastEdge choices room
    (fun i v hv=>(memberEdges i v hv).1.1)
    (fun i hy=>(Finset.mem_erase.mp hy).1 rfl)
    (fun i v hv=>⟨(memberEdges i v hv).1.2,(memberEdges i v hv).2⟩)

#print axioms odd_path
#print axioms commonNeighbours
#print axioms odd_path_from_degrees

end Erdos556External.C13FreshCommonNeighbours

namespace Erdos556External.C13FreshCommonNeighbours

open RamseyC9 C13BipartiteDefects
set_option autoImplicit false

/-- Use (j) distinct intermediate vertices on the first shore and
reserve the final vertex on the opposite shore. -/
theorem from_shore_pool {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (j : Nat) (x last y : Fin n) (xSide : x∈side part c)
    (lastSide : last∈side part c) (ySide : y∈side part (!c)) (different : x≠last)
    (closing : G.Adj last y) (P : Finset (Fin n)) (large : j≤P.card)
    (inside : P⊆side part c) (fresh : ∀ v∈P,v≠x ∧ v≠last)
    (direct : (side part (!c)).card+2 ≤
      G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) last)
    (initial : ∀ v∈P,(side part (!c)).card+2 ≤
      G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) v)
    (ends : ∀ v∈P,(side part (!c)).card+j+2 ≤
      G.degreeIn (sideList part (!c)) v+G.degreeIn (sideList part (!c)) last)
    (internal : ∀ u∈P,∀ v∈P,(side part (!c)).card+j+2 ≤
      G.degreeIn (sideList part (!c)) u+G.degreeIn (sideList part (!c)) v) :
    Nonempty (G.SimplePath (2*(j+1)+1) x y) := by
  classical
  obtain ⟨m,unique,selected⟩ := pick j (fun _=>P) (fun i=>i.isLt.trans_le large)
  let tail : Fin (j+1)→Fin n := Fin.snoc (α := fun _=>Fin n) m last
  let a : Fin (j+2)→Fin n := Fin.cons x tail
  have tail_injective : Function.Injective tail := by
    intro u v
    refine Fin.lastCases ?_ (fun i=>?_) u
    · refine Fin.lastCases (fun _=>rfl) (fun i=>?_) v
      intro equal
      exact ((fresh (m i) (selected i)).2 (by simpa [tail] using equal.symm)).elim
    refine Fin.lastCases ?_ (fun k=>?_) v
    · intro equal
      exact ((fresh (m i) (selected i)).2 (by simpa [tail] using equal)).elim
    intro equal
    exact congrArg Fin.castSucc (unique (by simpa [tail] using equal))
  have tailNew (i : Fin (j+1)) : tail i≠x := by
    refine Fin.lastCases ?_ (fun k=>?_) i
    · simpa [tail] using different.symm
    simpa [tail] using (fresh (m k) (selected k)).1
  have injective : Function.Injective a := by
    intro u v
    refine Fin.cases ?_ (fun i=>?_) u
    · refine Fin.cases (fun _=>rfl) (fun k=>?_) v
      intro equal
      exact (tailNew k (by simpa [a] using equal.symm)).elim
    refine Fin.cases ?_ (fun k=>?_) v
    · intro equal
      exact (tailNew i (by simpa [a] using equal)).elim
    intro equal
    exact congrArg Fin.succ (tail_injective (by simpa [a] using equal))
  have first : a 0=x := by simp [a]
  have lastAt : a (Fin.last (j+1))=last := by
    change Fin.cons (α := fun _=>Fin n) x tail (Fin.last j).succ=last
    simp [tail]
  have middle (i : Fin (j+2)) (low : i.val≠0) (high : i.val≠j+1) : a i∈P := by
    let k : Fin j := ⟨i.val-1,by have h := i.isLt;omega⟩
    have eq : i=k.castSucc.succ := by
      apply Fin.ext
      change i.val=i.val-1+1
      omega
    rw [eq]
    simpa [a,tail] using selected k
  have stays (i : Fin (j+2)) : a i∈side part c := by
    by_cases low : i.val=0
    · have eq : i=0 := Fin.ext low
      rw [eq,first]
      exact xSide
    by_cases high : i.val=j+1
    · have eq : i=Fin.last (j+1) := Fin.ext high
      rw [eq,lastAt]
      exact lastSide
    exact inside (middle i low high)
  have reserves (i : Fin (j+1)) : (side part (!c)).card+i.val+2 ≤
      G.degreeIn (sideList part (!c)) (a i.castSucc)+G.degreeIn (sideList part (!c)) (a i.succ) := by
    have index := i.isLt
    have goesLast (high : i.val=j) : i.succ=Fin.last (j+1) := Fin.ext (by
      change i.val+1=j+1
      omega)
    by_cases low : i.val=0
    · have goesFirst : i.castSucc=0 := Fin.ext low
      rw [goesFirst,first]
      by_cases high : i.val=j
      · rw [goesLast high,lastAt,low,Nat.add_zero]
        exact direct
      have inP : a i.succ∈P := middle _ (by change i.val+1≠0;omega) (by change i.val+1≠j+1;omega)
      rw [low,Nat.add_zero]
      exact initial _ inP
    have inP : a i.castSucc∈P := middle _ low (by change i.val≠j+1;omega)
    by_cases high : i.val=j
    · rw [goesLast high,lastAt,high]
      exact ends _ inP
    have nextInside : a i.succ∈P := middle _ (by change i.val+1≠0;omega) (by change i.val+1≠j+1;omega)
    exact (Nat.add_le_add_right (Nat.add_le_add_left (by omega : i.val≤j) _) _).trans
      (internal _ inP _ nextInside)
  have edge : G.Adj (a (Fin.last (j+1))) y := lastAt.symm ▸ closing
  have path := odd_path_from_degrees G part c a injective stays y ySide edge reserves
  simpa only [first] using path

#print axioms from_shore_pool

end Erdos556External.C13FreshCommonNeighbours

/-! Christian Hissibini, private. The missing column of a vertex is
disjoint from the missing rows of its actual neighbours. -/
namespace Erdos556External.C13RowColumnBudget

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false

macro "rowColumnTotal%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem pays_neighbour_rows {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j)
    (y : Fin n) (ySide : y∈side part (!c))
    (S : Finset (Fin n)) (within : S⊆side part c) (touch : ∀ x∈S,G.Adj y x) :
    G.edgeCount+(∑ x∈S,(defects G part c x).card)+(defects G part (!c) y).card≤
      (side part c).card*(side part (!c)).card := by
  classical
  let D := defects G part (!c) y
  have withinD : D⊆side part c := by
    intro x hx
    have fit := (defects_spec.mp hx).1
    simpa only [Bool.not_not] using fit
  have disjoint : Disjoint S D := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact (defects_spec.mp hy).2 (touch x hx))
  have column (x : Fin n) (hx : x∈D) : 1≤(defects G part c x).card := by
    have absent := (defects_spec.mp hx).2
    exact Finset.card_pos.mpr ⟨y,defects_spec.mpr ⟨ySide,fun edge=>absent (G.symmetric edge)⟩⟩
  have cost := Finset.sum_le_sum (s:=D) column
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cost
  have collected := Finset.sum_le_sum_of_subset (f:=fun x=>(defects G part c x).card)
    (Finset.union_subset within withinD)
  rw [Finset.sum_union disjoint] at collected
  have exactBudget := oriented G part proper c
  change G.edgeCount+(∑ x∈S,(defects G part c x).card)+D.card≤_
  omega

theorem high_neighbour {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j)
    (sizes : (side part c).card=20 ∧ (side part (!c)).card=20)
    (x y : Fin n) (ySide : y∈side part (!c)) (dense : 400≤G.edgeCount+83)
    (degree : 10≤G.degreeIn (sideList part c) y) :
    ∃ v∈(neighbors G part (!c) y).erase x,12≤G.degreeIn (sideList part (!c)) v := by
  classical
  by_contra! none
  let S := (neighbors G part (!c) y).erase x
  have inside (v : Fin n) (hv : v∈S) : v∈side part c := by
    have fit := (neighbors_spec.mp (Finset.mem_erase.mp hv).2).1
    simpa only [Bool.not_not] using fit
  have link (v : Fin n) (hv : v∈S) : G.Adj y v := (neighbors_spec.mp (Finset.mem_erase.mp hv).2).2
  have bound (v : Fin n) (hv : v∈S) : 9≤(defects G part c v).card := by
    have small := none v hv
    have row := (rowColumnTotal% Erdos556External.C13BipartiteDefects.row_total) G part c v
    rw [sizes.2] at row
    omega
  have yBound := (rowColumnTotal% Erdos556External.C13BipartiteDefects.row_total) G part (!c) y
  rw [Bool.not_not,sizes.1] at yBound
  have width : G.degreeIn (sideList part c) y≤S.card+1 := by
    have total := neighbors_card G part (!c) y
    rw [Bool.not_not] at total
    by_cases present : x∈neighbors G part (!c) y
    · unfold S
      rw [Finset.card_erase_of_mem present,total]
      omega
    unfold S
    rw [Finset.erase_eq_of_notMem present,total]
    omega
  have paid := Finset.sum_le_sum (s:=S) bound
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at paid
  have bill := pays_neighbour_rows G part c proper y ySide S inside link
  rw [sizes.1,sizes.2] at bill
  omega

#print axioms high_neighbour
#print axioms pays_neighbour_rows

end Erdos556External.C13RowColumnBudget

/-! Christian Hissibini, private. All five odd exterior lengths
rule out a pair of attached vertices on a nine-rim, regardless
of the edge between the exterior vertices. -/
namespace Erdos556External.C13AllRoutesNineAnchors

open RamseyC12 C12RostaFrame C12RimSplice C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

theorem excludes {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin (n-9)}
    (positiveX : 0<E.contact x) (positiveY : 0<E.contact y)
    (path : ∀ l : Nat,3≤l → l≤11 → l%2=1 → Nonempty ((relation E.graph).SimplePath l x y)) :
    False := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp positiveX
  obtain ⟨b,hb⟩ := Finset.card_pos.mp positiveY
  have join {u v : Fin (n-9)} (a : Fin 9) (d : Nat) (fit : d<9) (parity : d%2=0)
      (start : a∈C12RostaRed.touches r (E.label v))
      (end_ : cycleStep a d∈C12RostaRed.touches r (E.label u))
      (P : (relation E.graph).SimplePath (11-d) u v) : False := by
    have found := C13ExteriorRimSplice.along_exterior G r E fit a P end_ start
    have correct : d+1+(11-d)+1=13 := by omega
    rw [correct] at found
    exact avoid found
  obtain ⟨d,move⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a d.val=b at move
  have limit := d.isLt
  by_cases even : d.val%2=0
  · obtain ⟨P⟩ := path (11-d.val) (by omega) (by omega) (by omega)
    exact join a d.val limit even ha (move.symm ▸ hb) P.reverse
  have back := shift_reverse a b d.isLt.le move.symm
  obtain ⟨P⟩ := path (11-(9-d.val)) (by omega) (by omega) (by omega)
  exact join b (9-d.val) (by omega) (by omega) hb (back ▸ ha) P

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13AllRoutesNineAnchors

/-! Christian Hissibini, private. The double-contact classes on the
actual nine-rim. Edges connect neighbouring classes, and each pair
of neighbouring classes forbids a simple three-edge path between them. -/
namespace Erdos556External.C13DoubleNineClasses

open RamseyC12 C12RostaFrame C12RostaRed C12RimSplice C13RimExterior C13ShortestOddRim
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def anchors (i : Fin 9) : Finset (Fin 9) :=
  {cycleStep i 8,cycleStep i 1}

def Neighbours (i j : Fin 9) : Prop :=
  cycleStep i 1=j ∨ cycleStep j 1=i

instance (i j : Fin 9) : Decidable (Neighbours i j) := by
  unfold Neighbours
  infer_instance

private theorem forward : ∀ i : Fin 9,anchors (cycleStep i 1)={i,cycleStep i 2} := by
  decide +kernel

private theorem backward : ∀ i : Fin 9,anchors (cycleStep i 8)={i,cycleStep i 7} := by
  decide +kernel

private theorem zero : ∀ i : Fin 9,cycleStep i 0=i := by decide +kernel

theorem centre {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (x : Fin (n-9)) (two : E.contact x=2) :
    ∃ i : Fin 9,touches r (E.label x)=anchors i := by
  let A := touches r (E.label x)
  change A.card=2 at two
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card from by omega)
  have remains : (A.erase a).card=1 := by rw [Finset.card_erase_of_mem ha,two]
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(A.erase a).card from by omega)
  obtain ⟨diff,present⟩ := Finset.mem_erase.mp hb
  have pairs : ({a,b} : Finset (Fin 9))=A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | equal
      · exact ha
      obtain rfl := Finset.mem_singleton.mp equal
      exact present
    rw [Finset.card_insert_of_notMem (by simpa using diff.symm),Finset.card_singleton,two]
  obtain ⟨i,move⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a i.val=b at move
  rcases spoke_gap G r (by decide) (by decide) shorter (E.label x) (E.fresh x) a i.isLt
    ha (move.symm ▸ present) with d | d | d
  · rw [d,zero] at move
    exact (diff move.symm).elim
  · rw [d] at move
    exact ⟨cycleStep a 1,by rw [forward,move];exact pairs.symm⟩
  have seven : i.val=7 := d
  rw [seven] at move
  exact ⟨cycleStep a 8,by rw [backward,move];exact pairs.symm⟩

private theorem short_arc : ∀ i j : Fin 9,¬Neighbours i j →
    ∃ a b d : Fin 9,a∈anchors i ∧ b∈anchors j ∧ d.val%2=0 ∧ d.val≤4 ∧
      (cycleStep a d.val=b ∨ cycleStep b d.val=a) := by decide +kernel

theorem neighbours_of_edge {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) {x y : Fin (n-9)} {i j : Fin 9}
    (xClass : touches r (E.label x)=anchors i) (yClass : touches r (E.label y)=anchors j)
    (edge : (relation E.graph).Adj x y) : Neighbours i j := by
  by_contra! different
  obtain ⟨a,b,d,ha,hb,even,small,forwardOrBack⟩ := short_arc i j different
  rw [←xClass] at ha
  rw [←yClass] at hb
  have physical : G.adj (E.label x) (E.label y)=true := edge
  have distinct : E.label x≠E.label y := by
    intro equal
    rw [equal,G.loopless] at physical
    cases physical
  apply shorter (d.val+3) (by omega) (by omega)
  rcases forwardOrBack with move | move
  · exact addTwo G r d.isLt (E.label y) (E.label x) (E.fresh y) (E.fresh x) distinct.symm
      ((G.symm _ _).trans physical) a ha (move.symm ▸ hb)
  exact addTwo G r d.isLt (E.label x) (E.label y) (E.fresh x) (E.fresh y) distinct
    physical b hb (move.symm ▸ ha)

private theorem complement : ∀ i : Fin 9,
    cycleStep (cycleStep i 1) 8∈anchors (cycleStep i 1) := by decide +kernel

theorem no_three_across {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin (n-9)} {i : Fin 9}
    (xClass : touches r (E.label x)=anchors i)
    (yClass : touches r (E.label y)=anchors (cycleStep i 1)) :
    ¬Nonempty ((relation E.graph).SimplePath 3 x y) := by
  rintro ⟨path⟩
  have hx : cycleStep i 1∈touches r (E.label x) := xClass.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hy : cycleStep (cycleStep i 1) 8∈touches r (E.label y) := yClass.symm ▸ complement i
  exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=8) (by decide) (cycleStep i 1) path.reverse hy hx)

#print axioms centre
#print axioms neighbours_of_edge
#print axioms no_three_across

end Erdos556External.C13DoubleNineClasses

/-! Christian Hissibini, private. In a cut without three-edge paths
between the two classes, charge each edge to its unique incident
neighbour on at least one side. -/
namespace Erdos556External.C13StarCut

open RamseyC9
set_option autoImplicit false

noncomputable def crossing {n : Nat} (H : Graph n) (A B : Finset (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact (A.product B).filter (fun e=>H.Adj e.1 e.2)

theorem crossing_spec {n : Nat} {H : Graph n} {A B : Finset (Fin n)} {e : Fin n×Fin n} :
    e∈crossing H A B ↔ e.1∈A ∧ e.2∈B ∧ H.Adj e.1 e.2 := by
  classical
  simp [crossing,and_assoc]

theorem cap {n : Nat} (H : Graph n) (A B : Finset (Fin n)) (apart : Disjoint A B)
    (avoid : ∀ x∈A,∀ y∈B,¬Nonempty (H.SimplePath 3 x y)) :
    (crossing H A B).card≤A.card+B.card := by
  classical
  have diff {x y : Fin n} (hx : x∈A) (hy : y∈B) : x≠y := by
    intro equal
    exact (Finset.disjoint_left.mp apart) (equal ▸ hx) hy
  let many (x y : Fin n) : Prop := ∃ z∈B,z≠y ∧ H.Adj x z
  have opposing (x y : Fin n) (hx : x∈A) (hy : y∈B) (xy : H.Adj x y)
      (manyX : many x y) (u : Fin n) (hu : u∈A) (uy : H.Adj u y) : u=x := by
    by_contra unequal
    obtain ⟨v,hv,vy,xv⟩ := manyX
    let route : Fin 4→Fin n := ![u,y,x,v]
    have once : Function.Injective route := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [route] at eq <;>
        first | rfl | exact (unequal eq).elim | exact (unequal eq.symm).elim |
          exact (vy eq).elim | exact (vy eq.symm).elim |
          exact (diff hu hy eq).elim | exact (diff hu hy eq.symm).elim |
          exact (diff hu hv eq).elim | exact (diff hu hv eq.symm).elim |
          exact (diff hx hy eq).elim | exact (diff hx hy eq.symm).elim |
          exact (diff hx hv eq).elim | exact (diff hx hv eq.symm).elim
    have links (i : Fin 3) : H.Adj (route i.castSucc) (route i.succ) := by
      fin_cases i
      · exact uy
      · exact H.symmetric xy
      exact xv
    exact avoid u hu v hv ⟨⟨route,once,rfl,rfl,links⟩⟩
  let charge (e : Fin n×Fin n) := if many e.1 e.2 then e.2 else e.1
  have into (e : Fin n×Fin n) (he : e∈crossing H A B) : charge e∈A∪B := by
    obtain ⟨ha,hb,_⟩ := crossing_spec.mp he
    by_cases split : many e.1 e.2
    · exact Finset.mem_union_right _ (by simpa [charge,split] using hb)
    exact Finset.mem_union_left _ (by simpa [charge,split] using ha)
  have unique : Set.InjOn charge (crossing H A B) := by
    intro e he f hf same
    obtain ⟨xe,ye,ee⟩ := crossing_spec.mp he
    obtain ⟨xf,yf,ef⟩ := crossing_spec.mp hf
    by_cases re : many e.1 e.2 <;> by_cases rf : many f.1 f.2
    · have y : e.2=f.2 := by simpa [charge,re,rf] using same
      have x : f.1=e.1 := opposing _ _ xe ye ee re _ xf (y.symm ▸ ef)
      exact Prod.ext x.symm y
    · have equal : f.1=e.2 := by simpa [charge,re,rf] using same.symm
      exact (diff xf ye equal).elim
    · have equal : e.1=f.2 := by simpa [charge,re,rf] using same
      exact (diff xe yf equal).elim
    have x : e.1=f.1 := by simpa [charge,re,rf] using same
    have y : f.2=e.2 := by
      by_contra neq
      exact re ⟨f.2,yf,neq,x.symm ▸ ef⟩
    exact Prod.ext x y.symm
  have count := Finset.card_le_card_of_injOn charge into unique
  exact count.trans (Finset.card_union_le _ _)

#print axioms cap

end Erdos556External.C13StarCut

/-! Christian Hissibini, private. Pay for the double-contact cut by
the nine pairs of consecutive classes. Each exterior double-contact
vertex appears in two of those pairs. -/
namespace Erdos556External.C13DoubleNineBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13DoubleNineClasses C13BipartiteDefects C13StarCut
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "nineBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DefectPacking name.getId))

def doubleVertices {n : Nat} {G : Graph n} {r : Rim G 9} (E : Exterior G r) :
    Finset (Fin (n-9)) :=
  Finset.univ.filter (fun x=>E.contact x=2)

private theorem shift_bijective : Function.Bijective (fun i : Fin 9=>cycleStep i 1) := by
  constructor <;> decide +kernel

private theorem shift_ne : ∀ i : Fin 9,cycleStep i 1≠i := by decide +kernel

theorem cut_cap {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (avoid : ¬G.ContainsCycle 13)
    (part : Fin (n-9)→Bool)
    (proper : ∀ x y,(relation E.graph).Adj x y → part x≠part y) :
    (crossing (relation E.graph) (doubleVertices E∩side part false)
      (doubleVertices E∩side part true)).card≤2*(doubleVertices E).card := by
  classical
  let H := relation E.graph
  let D := doubleVertices E
  let centreAt (x : Fin (n-9)) : Fin 9 :=
    if h : x∈D then Classical.choose (centre G r E shorter x (Finset.mem_filter.mp h).2) else 0
  have known (x : Fin (n-9)) (hx : x∈D) : touches r (E.label x)=anchors (centreAt x) := by
    rw [show centreAt x=Classical.choose (centre G r E shorter x (Finset.mem_filter.mp hx).2) by
      unfold centreAt;rw [dif_pos hx]]
    exact Classical.choose_spec (centre G r E shorter x (Finset.mem_filter.mp hx).2)
  let C (i : Fin 9) := D.filter (fun x=>centreAt x=i)
  let normalize (e : Fin (n-9)×Fin (n-9)) := if part e.1 then e.swap else e
  let bucket (i : Fin 9) := (crossing H (C i) (C (cycleStep i 1))).image normalize
  have cover : crossing H (D∩side part false) (D∩side part true)⊆Finset.univ.biUnion bucket := by
    rintro ⟨x,y⟩ memberXY
    obtain ⟨lx,ly,adjacent⟩ := crossing_spec.mp memberXY
    obtain ⟨inX,onLeft⟩ := Finset.mem_inter.mp lx
    obtain ⟨inY,onRight⟩ := Finset.mem_inter.mp ly
    have left := (member part false x).mp onLeft
    have right := (member part true y).mp onRight
    rcases neighbours_of_edge G r E shorter (known x inX) (known y inY) adjacent with step | step
    · refine Finset.mem_biUnion.mpr ⟨centreAt x,Finset.mem_univ _,Finset.mem_image.mpr ⟨(x,y),?_,?_⟩⟩
      · exact crossing_spec.mpr ⟨Finset.mem_filter.mpr ⟨inX,rfl⟩,
          Finset.mem_filter.mpr ⟨inY,step.symm⟩,adjacent⟩
      simp [normalize,left]
    refine Finset.mem_biUnion.mpr ⟨centreAt y,Finset.mem_univ _,Finset.mem_image.mpr ⟨(y,x),?_,?_⟩⟩
    · exact crossing_spec.mpr ⟨Finset.mem_filter.mpr ⟨inY,rfl⟩,
        Finset.mem_filter.mpr ⟨inX,step.symm⟩,H.symmetric adjacent⟩
    simp [normalize,right]
  have bound (i : Fin 9) : (bucket i).card≤(C i).card+(C (cycleStep i 1)).card := by
    have apart : Disjoint (C i) (C (cycleStep i 1)) := Finset.disjoint_left.mpr (by
      intro x hx hy
      exact shift_ne i ((Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2))
    have impossible (x : Fin (n-9)) (hx : x∈C i) (y : Fin (n-9)) (hy : y∈C (cycleStep i 1)) :
        ¬Nonempty (H.SimplePath 3 x y) := by
      have left := known x (Finset.mem_filter.mp hx).1
      have right := known y (Finset.mem_filter.mp hy).1
      rw [(Finset.mem_filter.mp hx).2] at left
      rw [(Finset.mem_filter.mp hy).2] at right
      exact no_three_across G r E avoid left right
    exact Finset.card_image_le.trans (C13StarCut.cap H _ _ apart impossible)
  have partition : (∑ i : Fin 9,(C i).card)=D.card := by
    simp only [C,Finset.card_eq_sum_ones]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    symm
    rw [Finset.sum_eq_single (centreAt x)]
    · simp
    · intro i _ different
      simp [Ne.symm different]
    simp
  let rotation := Equiv.ofBijective _ shift_bijective
  have reindex : (∑ i : Fin 9,(C (cycleStep i 1)).card)=∑ i : Fin 9,(C i).card :=
    rotation.sum_comp (fun i=>(C i).card)
  have grouped := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound i)
  rw [Finset.sum_add_distrib,reindex,partition] at total
  change (crossing H (D∩side part false) (D∩side part true)).card≤2*D.card
  omega

theorem budget {G : Graph 49} {r : Rim G 9} (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (avoid : ¬G.ContainsCycle 13)
    (part : Fin 40→Bool)
    (proper : ∀ x y,(relation E.graph).Adj x y → part x≠part y)
    (left : (side part false).card=20) (right : (side part true).card=20)
    (cost : G.edgeCount≤9+(∑ i,E.contact i)+E.graph.edgeCount)
    (dense : 392≤G.edgeCount) :
    (doubleVertices E).card≤26 ∧ 400≤(relation E.graph).edgeCount+83 := by
  classical
  let H := relation E.graph
  let D := doubleVertices E
  let X := D∩side part false
  let Y := D∩side part true
  let present := crossing H X Y
  let absent := (nineBudget% Erdos556External.C13DefectPacking.missingPairs) H X Y
  have eq : H.edgeCount=E.graph.edgeCount := edge_count _
  have total : X.card+Y.card=D.card := by
    have covers : X∪Y=D := by
      ext x
      cases colour : part x <;> simp [X,Y,member,colour]
    have disjoint : Disjoint X Y := Finset.disjoint_left.mpr (by
      intro x hx hy
      have a := (member part false x).mp (Finset.mem_inter.mp hx).2
      have b := (member part true x).mp (Finset.mem_inter.mp hy).2
      cases a.symm.trans b)
    rw [←Finset.card_union_of_disjoint disjoint,covers]
  have area : present.card+absent.card=X.card*Y.card := by
    have covers : present∪absent=X.product Y := by
      ext e
      rcases e with ⟨x,y⟩
      by_cases adj : H.Adj x y
      · simp [present,absent,crossing_spec,(nineBudget% Erdos556External.C13DefectPacking.pair_spec),adj]
      simp [present,absent,crossing_spec,(nineBudget% Erdos556External.C13DefectPacking.pair_spec),adj]
    have apart : Disjoint present absent := Finset.disjoint_left.mpr (by
      intro e pe ae
      rcases e with ⟨x,y⟩
      exact ((nineBudget% Erdos556External.C13DefectPacking.pair_spec).mp ae).2.2
        (crossing_spec.mp pe).2.2)
    rw [←Finset.card_union_of_disjoint apart,covers]
    simp
  have missing : H.edgeCount+absent.card≤400 := by
    let S := (nineBudget% Erdos556External.C13DefectPacking.missingPairs) H (side part false) (side part true)
    have into : absent⊆S := by
      rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,bad⟩ := (nineBudget% Erdos556External.C13DefectPacking.pair_spec).mp h
      exact (nineBudget% Erdos556External.C13DefectPacking.pair_spec).mpr
        ⟨(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hy).2,bad⟩
    have bill := oriented H part proper false
    have count := (nineBudget% Erdos556External.C13DefectPacking.count_rows) H part false (side part false)
    change S.card=_ at count
    rw [←count] at bill
    change H.edgeCount+S.card=(side part false).card*(side part true).card at bill
    rw [left,right] at bill
    have cap := Finset.card_le_card into
    omega
  have sumCap : (∑ x,E.contact x)≤40+D.card := by
    have each (x : Fin 40) : E.contact x≤1+(if x∈D then 1 else 0) := by
      have bound := E.cap (by decide) (by decide) shorter x
      by_cases yes : x∈D
      · simpa [yes] using bound
      have different : E.contact x≠2 := fun eq=>yes (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
      rw [if_neg yes]
      omega
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun x _=>each x)
    rw [Finset.sum_add_distrib] at all
    have count : (∑ x : Fin 40,if x∈D then 1 else 0)=D.card := by
      rw [←Finset.sum_filter]
      simp
    rw [count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one] at all
    exact all
  have bound := cut_cap G r E shorter avoid part proper
  change present.card≤2*D.card at bound
  have elementary : ∀ a b : Fin 21,20*a.val+20*b.val≤400+a.val*b.val := by decide +kernel
  have pCap : X.card≤20 := by rw [←left]; exact Finset.card_le_card Finset.inter_subset_right
  have qCap : Y.card≤20 := by rw [←right]; exact Finset.card_le_card Finset.inter_subset_right
  have product := elementary ⟨X.card,by omega⟩ ⟨Y.card,by omega⟩
  change 20*X.card+20*Y.card≤400+X.card*Y.card at product
  change X.card+Y.card=D.card at total
  change D.card≤26 ∧ 400≤H.edgeCount+83
  constructor <;> omega

#print axioms cut_cap
#print axioms budget

end Erdos556External.C13DoubleNineBudget

/-! Christian Hissibini, private. If the first nine-rim of the
spanning block leaves a non-bipartite graph, recruit a second actual
nine-rim. The common exterior is bipartite with at most eight defects. -/
namespace Erdos556External.C13TwoNineRims

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior
open C13OddRimBudget C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open scoped BigOperators
set_option autoImplicit false

private theorem cut_bound {n : Nat} {G : Graph n} {r : Rim G 9} (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) : (∑ i,E.contact i)≤2*(n-9) := by
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>E.cap (by decide) (by decide) shorter i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at all
  exact all

private theorem no_late_rim {n k : Nat} (G : Graph n) (R : Rim G k)
    (nCap : n≤40) (lo : 11≤k) (parity : k%2=1)
    (shorter : MissingShorterOdd G k) :
    G.edgeCount≤279 := by
  have physicalBound := physical G R parity (by omega) shorter ((n-k)*(n-k)/4)
    (fun H none=>ActualMantelCore.edge_bound H
      (triangle_free_of_no_three H (none 3 (by decide) (by omega))))
  have remain : n-k≤29 := by omega
  have area := Nat.div_le_div_right (c:=4) (Nat.mul_le_mul remain remain)
  change (n-k)*(n-k)/4≤210 at area
  omega

theorem recruit {G : Graph 49} {r : Rim G 9} (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (odd : ¬(relation E.graph).Bipartite)
    (dense : 392≤G.edgeCount)
    (sum : G.edgeCount≤9+(∑ i,E.contact i)+E.graph.edgeCount) :
    ∃ R : Rim E.graph 9, ∃ F : Exterior E.graph R, ∃ part : Fin 31→Bool,
      303≤E.graph.edgeCount ∧ 232≤F.graph.edgeCount ∧
      E.graph.edgeCount≤9+(∑ i,F.contact i)+F.graph.edgeCount ∧
      (∀ i j,(relation F.graph).Adj i j→part i≠part j) ∧
      (∀ c : Bool,13≤(side part c).card ∧ (side part c).card≤18) ∧
      (side part false).card*(side part true).card≤(relation F.graph).edgeCount+8 := by
  classical
  have firstCut := cut_bound E shorter
  change (∑ i,E.contact i)≤80 at firstCut
  have first : 303≤E.graph.edgeCount := by omega
  have inherited := E.missing shorter
  obtain ⟨k,lo,parity,⟨R⟩,missing⟩ := C13ActualGirth.actual_shortest_odd E.graph odd
  have nine : k=9 := by
    by_contra! different
    by_cases below : k<9
    · exact inherited k parity below (exactRim E.graph R)
    have small := no_late_rim E.graph R (by decide) (by omega) parity missing
    omega
  subst k
  obtain ⟨F,cost⟩ := exists_exterior E.graph R (by decide) missing
  have secondCut := cut_bound F missing
  change (∑ i,F.contact i)≤62 at secondCut
  have second : 232≤F.graph.edgeCount := by omega
  have pairBipartite : (relation F.graph).Bipartite := by
    by_contra odd
    obtain ⟨k,lo,parity,⟨S⟩,shortest⟩ := C13ActualGirth.actual_shortest_odd F.graph odd
    have good : 9≤k := by
      by_contra! below
      exact F.missing missing k parity below (exactRim F.graph S)
    have cap := physical F.graph S parity (by omega) shortest ((31-k)*(31-k)/4)
      (fun H none=>ActualMantelCore.edge_bound H
        (triangle_free_of_no_three H (none 3 (by decide) (by omega))))
    have remain : 31-k≤22 := by omega
    have area := Nat.div_le_div_right (c:=4) (Nat.mul_le_mul remain remain)
    change (31-k)*(31-k)/4≤121 at area
    have count := calc
      F.graph.edgeCount ≤ 2*31-k+(31-k)*(31-k)/4 := by exact cap
      _ ≤ 174 := by omega
    omega
  obtain ⟨part,proper⟩ := pairBipartite
  have eq : (relation F.graph).edgeCount=F.graph.edgeCount := edge_count _
  have fits : ∀ c : Bool,13≤(side part c).card ∧ (side part c).card≤18 := by
    intro c
    let a := (side part c).card
    let b := (side part (!c)).card
    have sizes := size_sum part c
    change a+b=31 at sizes
    have edges := oriented (relation F.graph) part proper c
    change (relation F.graph).edgeCount+_ = a*b at edges
    have product : 232≤a*b := by rw [eq] at edges;omega
    have integer : ∀ u v : Fin 32,u.val+v.val=31 → 232≤u.val*v.val →
        13≤u.val ∧ u.val≤18 := by decide +kernel
    exact integer ⟨a,by omega⟩ ⟨b,by omega⟩ sizes product
  have maximum := C13NineRimNumbers.product (side part false).card (side part true).card
  have size := size_sum part false
  change (side part false).card+(side part true).card=31 at size
  rw [size] at maximum
  have defects : (side part false).card*(side part true).card≤(relation F.graph).edgeCount+8 := by
    rw [eq]
    omega
  exact ⟨R,F,part,first,second,cost,proper,fits,defects⟩

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C13TwoNineRims

/-! Christian Hissibini, private. Close the non-bipartite remainder
at order 49 by applying both nine-rim attachment exclusions to
the common labelled exterior. -/
namespace Erdos556External.C13TwoNineRimsClosure

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open scoped BigOperators
set_option autoImplicit false

macro "twoRimRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem weights (H : RamseyC9.Graph 31) (part : Fin 31→Bool)
    (proper : ∀ x y,H.Adj x y→part x≠part y)
    (sides : ∀ c : Bool,(side part c).card≤18)
    (missing : (side part false).card*(side part true).card≤H.edgeCount+8)
    (w : Fin 31→Nat) (cap : ∀ x,w x≤2)
    (none : ∀ x y, x∈side part false → y∈side part true → 0<w x → 0<w y → ¬H.Adj x y) :
    (∑ x,w x)≤36 := by
  classical
  let X := (side part false).filter (fun x=>0<w x)
  let Y := (side part true).filter (fun x=>0<w x)
  have xs : X⊆side part false := Finset.filter_subset _ _
  have ys : Y⊆side part true := Finset.filter_subset _ _
  have bill := rectangle_debt H part proper false X Y xs ys
    (fun x hx y hy=>none x y (xs hx) (ys hy) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  change H.edgeCount+X.card*Y.card≤(side part false).card*(side part true).card at bill
  have noMore : X.card*Y.card≤8 := by omega
  have xCap := (Finset.card_le_card xs).trans (sides false)
  have yCap := (Finset.card_le_card ys).trans (sides true)
  have count : X.card+Y.card≤18 := by
    by_cases left : X.card=0
    · omega
    by_cases right : Y.card=0
    · omega
    have add (a b : Nat) (ha : 0<a) (hb : 0<b) : a+b≤a*b+1 := by
      obtain ⟨u,eqU⟩ := Nat.exists_eq_add_of_le (show 1≤a by omega)
      obtain ⟨v,eqV⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
      rw [eqU,eqV,Nat.add_mul,Nat.mul_add,Nat.mul_add]
      simp only [Nat.one_mul,Nat.mul_one]
      omega
    have together := add X.card Y.card (by omega) (by omega)
    omega
  let selected := Finset.univ.filter (fun x=>0<w x)
  have cover : selected⊆X∪Y := by
    intro x hx
    have pos := (Finset.mem_filter.mp hx).2
    cases same : part x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(member part false x).mpr same,pos⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(member part true x).mpr same,pos⟩)
  have selectedCap := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have sum : (∑ x∈selected,w x)=∑ x,w x := Finset.sum_subset (Finset.filter_subset _ _) (by
    intro x _ no
    by_contra! positive
    exact no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
  have pay := Finset.sum_le_sum (s:=selected) (fun x _=>cap x)
  rw [sum,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at pay
  omega

theorem excludes {G : Graph 49} {r : Rim G 9} (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (odd : ¬(relation E.graph).Bipartite)
    (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (total : G.edgeCount≤9+(∑ i,E.contact i)+E.graph.edgeCount) : False := by
  classical
  obtain ⟨R,F,part,denseExterior,_,together,proper,sizes,missing⟩ := C13TwoNineRims.recruit E shorter odd dense total
  let H := relation F.graph
  change (side part false).card*(side part true).card≤H.edgeCount+8 at missing
  have commonBound : F.graph.edgeCount≤240 := by
    have sizes := size_sum part false
    change (side part false).card+(side part true).card=31 at sizes
    have product := C13NineRimNumbers.product (side part false).card (side part true).card
    rw [sizes] at product
    have edges := oriented H part proper false
    have eq : H.edgeCount=F.graph.edgeCount := edge_count _
    change H.edgeCount+_=(side part false).card*(side part true).card at edges
    omega
  have defectRoom : (side part false).card*(side part (!false)).card≤H.edgeCount+8 := missing
  have degree (c : Bool) (x : Fin 31) (present : x∈side part c) :
      5≤H.degreeIn (sideList part (!c)) x := by
    have row := (twoRimRow% Erdos556External.C13BipartiteDefects.row_total) H part c x
    have size := (sizes (!c)).1
    have all := oriented H part proper c
    have inside := Finset.singleton_subset_iff.mpr present
    have owned := Finset.sum_le_sum_of_subset (f:=fun z=>(defects H part c z).card) inside
    rw [Finset.sum_singleton] at owned
    have swappable : (side part c).card*(side part (!c)).card≤H.edgeCount+8 := by
      cases c
      · exact missing
      simpa only [Bool.not_true,Nat.mul_comm] using missing
    omega
  have possible (x y : Fin 31) (hx : x∈side part false) (hy : y∈side part true)
      (edge : H.Adj x y) : Nonempty (H.SimplePath 3 x y) ∧ Nonempty (H.SimplePath 5 x y) := by
    have degreeX := degree false x hx
    have degreeY := degree true y hy
    have sidesX := (sizes false).1
    have sidesY : 13≤(side part (!false)).card := (sizes true).1
    constructor
    · exact C13BipartiteThreePathVariable.path_three_with_degree H part proper false
        x y hx hy edge 5 degreeX degreeY (by omega)
    apply C13BipartiteFivePath.path_five H part proper false x y hx hy 5 5 degreeX degreeY
    · have bound := Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right sidesX 4)
      change _<H.edgeCount+4*((side part false).card-4)
      omega
    · have bound := Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right sidesY 4)
      change _<H.edgeCount+4*((side part (!false)).card-4)
      omega
    omega
  have avoidExterior : ¬E.graph.ContainsCycle 13 := by
    rintro ⟨f,once,adjacent⟩
    exact avoid ⟨E.label ∘ f,E.label.injective.comp once,adjacent⟩
  have shorterExterior := E.missing shorter
  have secondCut := weights H part proper (fun c=>(sizes c).2) missing F.contact
    (F.cap (by decide) (by decide) shorterExterior) (by
      intro x y hx hy posX posY edge
      obtain ⟨⟨P3⟩,⟨P5⟩⟩ := possible x y hx hy edge
      exact C13GirthNineAnchors.no_edge_with_two_routes E.graph R F shorterExterior avoidExterior
        posX posY P3 P5 edge)
  have second : (∑ x : Fin 31,F.contact x)≤36 := secondCut
  have combined : E.graph.edgeCount≤9+(∑ x : Fin 31,F.contact x)+F.graph.edgeCount := together
  omega

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13TwoNineRimsClosure

/-! Christian Hissibini, private. Opposite high-degree endpoints
in the balanced order-40 cut admit all five required odd paths. -/
namespace Erdos556External.C13NineDenseAllRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false

macro "denseNineRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    (sizes : (side part c).card=20 ∧ (side part (!c)).card=20)
    (x y : Fin n) (xSide : x∈side part c) (ySide : y∈side part (!c))
    (degreeX : 10≤G.degreeIn (sideList part (!c)) x)
    (degreeY : 10≤G.degreeIn (sideList part c) y)
    (dense : 400≤G.edgeCount+83) :
    ∀ l : Nat,3≤l → l≤11 → l%2=1 → Nonempty (G.SimplePath l x y) := by
  classical
  obtain ⟨last,lastIn,lastDegree⟩ :=
    C13RowColumnBudget.high_neighbour G part c proper sizes x y ySide dense degreeY
  have xLast : x≠last := (Finset.mem_erase.mp lastIn).1.symm
  have lastBefore := neighbors_spec.mp (Finset.mem_erase.mp lastIn).2
  have lastSide : last∈side part c := by simpa only [Bool.not_not] using lastBefore.1
  have lastEdge := G.symmetric lastBefore.2
  let good := (side part c).filter (fun u=>14≤G.degreeIn (sideList part (!c)) u)
  let bad := (side part c).filter (fun u=>¬14≤G.degreeIn (sideList part (!c)) u)
  have badDebt (u : Fin n) (hu : u∈bad) : 7≤(defects G part c u).card := by
    have d := (Finset.mem_filter.mp hu).2
    have all := (denseNineRow% Erdos556External.C13BipartiteDefects.row_total) G part c u
    rw [sizes.2] at all
    omega
  have badCost := Finset.sum_le_sum (s:=bad) badDebt
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at badCost
  have totalBudget := oriented G part proper c
  rw [sizes.1,sizes.2] at totalBudget
  have exactPay := Finset.sum_le_sum_of_subset (f:=fun u=>(defects G part c u).card)
    (show bad⊆side part c from Finset.filter_subset _ _)
  have partition : bad.card+good.card=20 := by
    have disjoint : Disjoint bad good := Finset.disjoint_left.mpr (by
      intro u hu hv
      exact (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    have cover : bad∪good=side part c := by
      ext u
      by_cases has : 14≤G.degreeIn (sideList part (!c)) u
      · simp [bad,good,has]
      have smaller := Nat.lt_of_not_ge has
      simp [bad,good,has,smaller]
    rw [←Finset.card_union_of_disjoint disjoint,cover,sizes.1]
  have big : 9≤good.card := by omega
  let available := (good.erase x).erase last
  have erase (s : Finset (Fin n)) (u : Fin n) : s.card≤(s.erase u).card+1 := by
    by_cases present : u∈s
    · rw [Finset.card_erase_of_mem present]
      omega
    rw [Finset.erase_eq_of_notMem present]
    omega
  have availableCap : 7≤available.card := by
    have first := erase good x
    have second := erase (good.erase x) last
    change _≤available.card+1 at second
    omega
  have memberGood (u : Fin n) (hu : u∈available) :
      u∈side part c ∧ 14≤G.degreeIn (sideList part (!c)) u := by
    exact Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
  have fresh (u : Fin n) (hu : u∈available) : u≠x ∧ u≠last :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,(Finset.mem_erase.mp hu).1⟩
  intro l low high parity
  let j := (l-3)/2
  have scale : 2*(j+1)+1=l := by dsimp [j];omega
  have jCap : j≤4 := by omega
  rw [←scale]
  apply C13FreshCommonNeighbours.from_shore_pool G part c j x last y xSide lastSide ySide
    xLast lastEdge available (by omega) (fun v hv=>(memberGood v hv).1) fresh
  · rw [sizes.2]
    omega
  · intro v hv
    have degree := (memberGood v hv).2
    rw [sizes.2]
    omega
  · intro v hv
    have degree := (memberGood v hv).2
    rw [sizes.2]
    omega
  intro u hu v hv
  have degreeU := (memberGood u hu).2
  have degreeV := (memberGood v hv).2
  rw [sizes.2]
  omega

#print axioms paths

end Erdos556External.C13NineDenseAllRoutes

/-! Christian Hissibini, private. Once one balanced shore of the
spanning nine-rim has only low-degree attached vertices, its
unused defect budget recruits a prescribed pair with all odd routes. -/
namespace Erdos556External.C13NineWeakShore

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "weakRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem excludes {G : Graph 49} {r : Rim G 9} (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20)
    (dense : 392≤G.edgeCount) (cost : G.edgeCount≤9+(∑ i,E.contact i)+E.graph.edgeCount)
    (part : Fin 40→Bool) (c : Bool)
    (proper : ∀ x y,(relation E.graph).Adj x y → part x≠part y)
    (sizes : (side part c).card=20 ∧ (side part (!c)).card=20)
    (low : ∀ x∈side part c,0<E.contact x → (relation E.graph).degreeIn (sideList part (!c)) x≤9) :
    False := by
  classical
  let H := relation E.graph
  let A := side part c
  let B := side part (!c)
  let P := A.filter (fun x=>0<E.contact x)
  let Y := B.filter (fun y=>0<E.contact y)
  let U := A \ P
  let u := P.card
  let d := fun x=>(defects H part c x).card
  have pSide : P⊆A := Finset.filter_subset _ _
  have ySide : Y⊆B := Finset.filter_subset _ _
  have uSide : U⊆A := Finset.sdiff_subset
  have aSize : A.card=20 := sizes.1
  have bSize : B.card=20 := sizes.2
  have Hcount : H.edgeCount=E.graph.edgeCount := edge_count _
  have contact (x : Fin 40) : E.contact x≤2 := E.cap (by decide) (by decide) shorter x
  have someP : P.Nonempty := by
    by_contra! none
    have empty : C13ZeroNine.withoutContacts E A=A := by
      ext x
      constructor
      · exact fun hx=>(Finset.mem_filter.mp hx).1
      intro hx
      have notPos : ¬0<E.contact x := fun pos=>Finset.notMem_empty x (none ▸ Finset.mem_filter.mpr ⟨hx,pos⟩)
      exact Finset.mem_filter.mpr ⟨hx,Nat.eq_zero_of_not_pos notPos⟩
    have limit := C13ZeroNine.zero_cap G r E shorter stable A (independent H part proper c)
    rw [empty,aSize] at limit
    omega
  obtain ⟨w,hw⟩ := someP
  have room := C13ZeroNine.zero_cap_of_contact G r E shorter stable A (independent H part proper c)
    w (pSide hw) (Finset.mem_filter.mp hw).2
  have zeroSide : C13ZeroNine.withoutContacts E A=U := by
    ext x
    simp only [C13ZeroNine.withoutContacts,U,P,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hx,zero⟩
      exact ⟨hx,fun h=>by have := h.2;omega⟩
    rintro ⟨hx,absent⟩
    exact ⟨hx,Nat.eq_zero_of_not_pos (fun pos=>absent ⟨hx,pos⟩)⟩
  rw [zeroSide] at room
  have share : U.card+u=20 := by
    have eq := Finset.card_sdiff_add_card_eq_card pSide
    rw [aSize] at eq
    exact eq
  have uMin : 5≤u := by omega
  have pay (x : Fin 40) (hx : x∈P) : 11≤d x := by
    have dx : H.degreeIn (sideList part (!c)) x≤9 := low x (pSide hx) (Finset.mem_filter.mp hx).2
    have row := (weakRow% Erdos556External.C13BipartiteDefects.row_total) H part c x
    rw [sizes.2] at row
    change H.degreeIn _ x+d x=20 at row
    omega
  have pPaid : 11*u≤∑ x∈P,d x := by
    have sum := Finset.sum_le_sum (s:=P) pay
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
    exact sum
  have missing := oriented H part proper c
  rw [sizes.1,sizes.2] at missing
  have split : (∑ x∈U,d x)+∑ x∈P,d x=∑ x∈A,d x := by
    exact Finset.sum_sdiff pSide
  change H.edgeCount+(∑ x∈A,d x)=400 at missing
  let live := Finset.univ.filter (fun x=>0<E.contact x)
  have inCut : live⊆P∪Y := by
    intro x hx
    have positive := (Finset.mem_filter.mp hx).2
    by_cases first : part x=c
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(member part c x).mpr first,positive⟩)
    have second : part x= !c := by cases c <;> cases h : part x <;> simp_all
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(member part (!c) x).mpr second,positive⟩)
  have headroom := (Finset.card_le_card inCut).trans (Finset.card_union_le _ _)
  have allContacts : (∑ x∈live,E.contact x)=∑ x,E.contact x :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro x _ missing
      by_contra! nonzero
      exact missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
  have cutBudget := Finset.sum_le_sum (s:=live) (fun x _=>contact x)
  rw [allContacts,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at cutBudget
  have yCap : Y.card≤20 := (Finset.card_le_card ySide).trans_eq bSize
  have uMax : u≤6 := by omega
  have rem : (∑ x∈U,d x)+9*u≤57 := by omega
  let badColumns := U.biUnion (defects H part c)
  have colCap : badColumns.card≤∑ x∈U,d x := Finset.card_biUnion_le
  have more : badColumns.card<Y.card := by omega
  have yChoice : (Y \ badColumns).Nonempty := by
    by_contra! missingY
    have tooFew : Y⊆badColumns := by
      intro y hy
      by_contra outside
      exact Finset.notMem_empty y (missingY ▸ Finset.mem_sdiff.mpr ⟨hy,outside⟩)
    exact (not_le_of_gt more) (Finset.card_le_card tooFew)
  obtain ⟨y,hy⟩ := yChoice
  obtain ⟨inY,clean⟩ := Finset.mem_sdiff.mp hy
  have yFit : y∈B := ySide inY
  have yMarked : 0<E.contact y := (Finset.mem_filter.mp inY).2
  have allEdges (x : Fin 40) (hx : x∈U) : H.Adj x y := by
    by_contra missingXY
    exact clean (Finset.mem_biUnion.mpr ⟨x,hx,defects_spec.mpr ⟨yFit,missingXY⟩⟩)
  have xChoice : ∃ x∈P,7≤H.degreeIn (sideList part (!c)) x := by
    by_contra! none
    have lost (x : Fin 40) (hx : x∈P) : 14≤d x := by
      have tiny := none x hx
      have row := (weakRow% Erdos556External.C13BipartiteDefects.row_total) H part c x
      rw [sizes.2] at row
      change H.degreeIn _ x+d x=20 at row
      omega
    have all := Finset.sum_le_sum (s:=P) lost
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at all
    omega
  obtain ⟨x,hx,degreeX⟩ := xChoice
  have xMarked : 0<E.contact x := (Finset.mem_filter.mp hx).2
  let Q := U.filter (fun q=>15≤H.degreeIn (sideList part (!c)) q)
  let T := U \ Q
  have qWithin : Q⊆U := Finset.filter_subset _ _
  have tDebt (v : Fin 40) (hv : v∈T) : 6≤d v := by
    obtain ⟨inU,notQ⟩ := Finset.mem_sdiff.mp hv
    have small : ¬15≤H.degreeIn (sideList part (!c)) v := fun h=>notQ (Finset.mem_filter.mpr ⟨inU,h⟩)
    have row := (weakRow% Erdos556External.C13BipartiteDefects.row_total) H part c v
    rw [sizes.2] at row
    change H.degreeIn _ v+d v=20 at row
    omega
  have tPay := Finset.sum_le_sum (s:=T) tDebt
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at tPay
  have tTotal : (∑ x∈T,d x)≤∑ x∈U,d x :=
    Finset.sum_le_sum_of_subset (show T⊆U from Finset.sdiff_subset)
  have shareU : T.card+Q.card=U.card := Finset.card_sdiff_add_card_eq_card qWithin
  have qCount : 5≤Q.card := by omega
  obtain ⟨last,atLast⟩ := Finset.card_pos.mp (by omega : 0<Q.card)
  have lastIn := qWithin atLast
  have notInP (v : Fin 40) (hv : v∈U) : v∉P := (Finset.mem_sdiff.mp hv).2
  have lastD : 15≤H.degreeIn (sideList part (!c)) last := (Finset.mem_filter.mp atLast).2
  have diff : x≠last := by
    intro eq
    exact notInP last lastIn (eq ▸ hx)
  let pool := Q.erase last
  have poolCard : 4≤pool.card := by
    change 4≤(Q.erase last).card
    rw [Finset.card_erase_of_mem atLast]
    omega
  have poolSince : pool⊆Q := Finset.erase_subset _ _
  have free (v : Fin 40) (hv : v∈pool) : v≠x ∧ v≠last := by
    refine ⟨?_,(Finset.mem_erase.mp hv).1⟩
    intro eq
    exact notInP v (qWithin (poolSince hv)) (eq.symm ▸ hx)
  apply C13AllRoutesNineAnchors.excludes G r E avoid xMarked yMarked
  intro l low high parity
  let j := (l-3)/2
  have scale : 2*(j+1)+1=l := by dsimp [j];omega
  have jCap : j≤4 := by omega
  rw [←scale]
  apply C13FreshCommonNeighbours.from_shore_pool H part c j x last y
    (pSide hx) (uSide lastIn) yFit diff (allEdges last lastIn) pool (by omega)
    (fun v hv=>uSide (qWithin (poolSince hv))) free
  · rw [sizes.2]
    omega
  · intro v hv
    have degree : 15≤H.degreeIn (sideList part (!c)) v := (Finset.mem_filter.mp (poolSince hv)).2
    rw [sizes.2]
    omega
  · intro v hv
    have degree : 15≤H.degreeIn (sideList part (!c)) v := (Finset.mem_filter.mp (poolSince hv)).2
    rw [sizes.2]
    omega
  intro u hu v hv
  have du : 15≤H.degreeIn (sideList part (!c)) u := (Finset.mem_filter.mp (poolSince hu)).2
  have dv : 15≤H.degreeIn (sideList part (!c)) v := (Finset.mem_filter.mp (poolSince hv)).2
  rw [sizes.2]
  omega

#print axioms excludes

end Erdos556External.C13NineWeakShore

/-! Christian Hissibini, private. The shortest-nine-cycle exclusion
for the spanning C13 block, with the actual exterior in each branch. -/
namespace Erdos556External.C13GirthNineFortyNine

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects

set_option autoImplicit false

theorem excludes (G : Graph 49) (r : Rim G 9)
    (shorter : MissingShorterOdd G 9) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (dense : 392≤G.edgeCount) : False := by
  classical
  obtain ⟨E,total⟩ := exists_exterior G r (by decide) shorter
  let H := relation E.graph
  by_cases bipartite : H.Bipartite
  · obtain ⟨part,proper⟩ := bipartite
    have cap (c : Bool) : (side part c).card≤20 :=
      E.stable_cap stable _ (independent H part proper c)
    have sizes := size_sum part false
    change (side part false).card+(side part true).card=40 at sizes
    have left : (side part false).card=20 := by have := cap false;have := cap true;omega
    have right : (side part true).card=20 := by omega
    have budget := (C13DoubleNineBudget.budget E shorter avoid part proper left right total dense).2
    let Eligible (c : Bool) := ∃ x∈side part c,0<E.contact x ∧ 10≤H.degreeIn (sideList part (!c)) x
    have noBoth : Eligible false → Eligible true → False := by
      rintro ⟨x,hx,markedX,dx⟩ ⟨y,hy,markedY,dy⟩
      exact C13AllRoutesNineAnchors.excludes G r E avoid markedX markedY
        (C13NineDenseAllRoutes.paths H part false proper ⟨left,right⟩ x y hx hy dx dy budget)
    by_cases many : Eligible false
    · apply C13NineWeakShore.excludes E shorter avoid stable dense total part true proper ⟨right,left⟩
      intro x hx markedX
      by_contra! high
      exact noBoth many ⟨x,hx,markedX,high⟩
    apply C13NineWeakShore.excludes E shorter avoid stable dense total part false proper ⟨left,right⟩
    intro x hx markedX
    by_contra! high
    exact many ⟨x,hx,markedX,high⟩
  exact C13TwoNineRimsClosure.excludes E shorter bipartite dense avoid total

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13GirthNineFortyNine
