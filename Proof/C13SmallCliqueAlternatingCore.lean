module
import all C13ColourSmallCliqueBoundedReturns

/-! Christian Hissibini, private. A core of a bipartite cut with minimum
degree d and no marked-to-marked path of length 2d. -/
namespace Erdos556External.C13SmallCliqueAlternatingCore

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open C12RostaFrame (Rim)
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

variable {n : Nat} {G : Graph n} {H L : Finset (Fin n)}

private structure Alternating (G : Graph n) (H L : Finset (Fin n)) (k : Nat) (x y : Fin n) where
  path : (relation G).SimplePath k x y
  on : ∀ i, path.vertex i∈(if i.val % 2 = 0 then H else L)

private def positions (k s : Nat) := (k+2-s)/2

private def atParity {k : Nat} (s : Nat) (side : s≤1) :
    Fin (positions k s) ↪ Fin (k+1) :=
  ⟨fun i=>⟨2*i.val+s,by have top := i.isLt;unfold positions at top;omega⟩,
    fun i j same=>Fin.ext (by have eq := congrArg Fin.val same;change 2*i.val+s=2*j.val+s at eq;omega)⟩

private def used {k : Nat} {x y : Fin n} (P : Alternating G H L k x y) (s : Nat) (side : s≤1) :
    Finset (Fin n) :=
  Finset.univ.map ((atParity s side).trans ⟨P.path.vertex,P.path.injective⟩)

private theorem used_size {k : Nat} {x y : Fin n} (P : Alternating G H L k x y)
    (s : Nat) (side : s≤1) : (used P s side).card=positions k s := by simp [used]

private theorem on_used {k : Nat} {x y : Fin n} (P : Alternating G H L k x y)
    {i : Fin (k+1)} (s : Nat) (side : s≤1) (parity : i.val%2=s) :
    P.path.vertex i∈used P s side := by
  let j : Fin (positions k s) := ⟨i.val/2,by have top := i.isLt;unfold positions;omega⟩
  have eq : atParity s side j=i := Fin.ext (by change 2*(i.val/2)+s=i.val;omega)
  exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,congrArg P.path.vertex eq⟩

private theorem inside_used {k : Nat} {x y : Fin n} (P : Alternating G H L k x y)
    (s : Nat) (side : s≤1) : used P s side ⊆ (if s=0 then H else L) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
  have atIndex := P.on (atParity s side i)
  have eq : (atParity s side i).val%2=s := by change (2*i.val+s)%2=s;omega
  change P.path.vertex (atParity s side i)∈_
  simpa only [eq] using atIndex

private theorem absent {k : Nat} {x y z : Fin n} (P : Alternating G H L k x y)
    (apart : Disjoint H L) (s : Nat) (side : s≤1) (shore : z∈(if s=0 then H else L))
    (fresh : z∉used P s side) : z∉Set.range P.path.vertex := by
  rintro ⟨i,rfl⟩
  by_cases same : i.val%2=s
  · exact fresh (on_used P s side same)
  have atIndex := P.on i
  by_cases zero : s=0
  · simp only [zero,ite_true] at shore
    have other : i.val%2≠0 := by omega
    simp only [other,ite_false] at atIndex
    exact Finset.disjoint_left.mp apart shore atIndex
  simp only [zero,ite_false] at shore
  have eq : i.val%2=0 := by omega
  simp only [eq,ite_true] at atIndex
  exact Finset.disjoint_left.mp apart atIndex shore

private theorem extend {k : Nat} {x y z : Fin n} (P : Alternating G H L k x y)
    (fresh : z∉Set.range P.path.vertex) (edge : G.adj y z=true)
    (shore : z∈(if (k+1)%2=0 then H else L)) : Nonempty (Alternating G H L (k+1) x z) := by
  let J := P.path.snoc z (fun i h=>fresh ⟨i,h⟩) edge
  refine ⟨⟨J,?_⟩⟩
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [J.last,Fin.val_last] using shore
  | cast i =>
    have eq : J.vertex i.castSucc=P.path.vertex i := by simp [J,RamseyC9.Graph.SimplePath.snoc]
    simpa only [eq,Fin.val_castSucc] using P.on i

private theorem recruit (apart : Disjoint H L) (d : Nat)
    (dl : ∀ x∈H,d≤(row G L x).card) (dr : ∀ x∈L,d≤(row G H x).card)
    {x : Fin n} (first : x∈H) (k : Nat) (fit : k<2*d) :
    ∃ y, Nonempty (Alternating G H L k x y) := by
  induction k with
  | zero =>
    let P := RamseyC9.Graph.SimplePath.single (relation G) x
    exact ⟨x,⟨⟨P,fun i=>by
      rw [show i=0 from Fin.ext (show i.val=0 by have := i.isLt;omega)]
      exact first⟩⟩⟩
  | succ k ih =>
    obtain ⟨y,⟨P⟩⟩ := ih (by omega)
    let s := (k+1)%2
    have side : s≤1 := by dsimp [s];omega
    let A := if s=0 then H else L
    have last : y∈(if k%2=0 then H else L) := by
      simpa only [P.path.last,Fin.val_last] using P.on (Fin.last k)
    have many : d≤(row G A y).card := by
      unfold A
      split
      · rename_i even
        have odd : k%2≠0 := by dsimp [s] at even;omega
        exact dr y (by simpa only [odd,ite_false] using last)
      · rename_i odd
        have even : k%2=0 := by dsimp [s] at odd;omega
        exact dl y (by simpa only [even,ite_true] using last)
    have count := used_size P s side
    have short : (used P s side).card<d := by
      rw [count]
      unfold positions
      dsimp [s]
      omega
    obtain ⟨z,neighbor,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card (short.trans_le many)
    obtain ⟨shore,edge⟩ := Finset.mem_filter.mp neighbor
    exact ⟨z,extend P (absent P apart s side shore fresh) edge shore⟩

def Free (G : Graph n) (H L : Finset (Fin n)) (d : Nat) : Prop :=
  ∀ x∈H,∀ y∈H,¬Nonempty (On (relation G) (2*d) x y (↑(H∪L) : Set (Fin n)))

structure Component (G : Graph n) (H L : Finset (Fin n)) (d : Nat) (x : Fin n) where
  marked : Finset (Fin n)
  other : Finset (Fin n)
  marked_sub : marked⊆H
  other_sub : other⊆L
  has : x∈marked
  marked_size : marked.card=d
  other_size : d≤other.card
  left_rows : ∀ u∈marked,row G L u=other
  right_rows : ∀ u∈other,row G H u=marked

private theorem not_new {k : Nat} {x y : Fin n} (P : Alternating G H L k x y)
    {d : Nat} (length : k+1=2*d) (apart : Disjoint H L) (free : Free G H L d)
    (first : x∈H) : row G H y ⊆ used P 0 (by decide) := by
  intro z hz
  obtain ⟨zH,edge⟩ := Finset.mem_filter.mp hz
  by_contra fresh
  have zero : (k+1)%2=0 := by omega
  obtain ⟨Q⟩ := extend P (absent P apart 0 (by decide) (by simpa using zH) fresh)
    edge (by simpa only [zero,ite_true] using zH)
  have inside (i : Fin (k+1+1)) : Q.path.vertex i∈H∪L := by
    have vertex := Q.on i
    split at vertex
    · exact Finset.mem_union_left _ vertex
    exact Finset.mem_union_right _ vertex
  exact free x first z zH ⟨length ▸ (⟨Q.path,inside⟩ : On (relation G) (k+1) x z (↑(H∪L) : Set (Fin n)))⟩

private def append {k : Nat} {u v z : Fin n} {S : Set (Fin n)}
    (P : On (relation G) k u v S) (fresh : z∉S) (edge : G.adj v z=true) :
    On (relation G) (k+1) u z (insert z S) := by
  let Q := P.path.snoc z (fun i eq=>fresh (eq ▸ P.contained i)) edge
  refine ⟨Q,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => exact Or.inl Q.last
  | cast i =>
    apply Or.inr
    have eq : Q.vertex i.castSucc=P.path.vertex i := by simp [Q,RamseyC9.Graph.SimplePath.snoc]
    simpa only [eq] using P.contained i

theorem component (apart : Disjoint H L) (d : Nat) (positive : 1≤d) (free : Free G H L d)
    (dl : ∀ u∈H,d≤(row G L u).card) (dr : ∀ u∈L,d≤(row G H u).card)
    {x : Fin n} (first : x∈H) : Nonempty (Component G H L d x) := by
  classical
  let k := 2*d-1
  have size : k+1=2*d := by dsimp [k];omega
  have odd : k%2≠0 := by omega
  obtain ⟨y,⟨P⟩⟩ := recruit apart d dl dr first k (by omega)
  have tail : y∈L := by simpa only [P.path.last,Fin.val_last,odd,ite_false] using P.on (Fin.last k)
  let D := used P 0 (by decide)
  let B := row G L x
  have dCount : D.card=d := by
    rw [used_size]
    unfold positions
    omega
  have dSub : D⊆H := by simpa using inside_used P 0 (by decide)
  have here : x∈D := by
    have start : P.path.vertex (0 : Fin (k+1))=x := P.path.first
    exact start ▸ on_used P 0 (by decide) (i:=0) (by simp)
  have subset y (hy : y∈L) (surrounded : row G H y⊆D) : row G H y=D :=
    Finset.eq_of_subset_of_card_le surrounded (dCount ▸ dr y hy)
  have endRow := subset y tail (not_new P size apart free first)
  have finalTouch : x∈row G H y := endRow.symm ▸ here
  have closed : G.adj y x=true := (Finset.mem_filter.mp finalTouch).2
  let R : Rim G (k+1) := ⟨⟨P.path.vertex,P.path.injective⟩,by
    intro i j step
    change G.adj (P.path.vertex i) (P.path.vertex j)=true
    have iTop := i.isLt
    by_cases middle : i.val+1<k+1
    · rw [Nat.mod_eq_of_lt middle] at step
      let l : Fin k := ⟨i.val,by omega⟩
      have prev : l.castSucc=i := Fin.ext rfl
      have next : l.succ=j := Fin.ext step.symm
      have e : G.adj (P.path.vertex l.castSucc) (P.path.vertex l.succ)=true := P.path.consecutive l
      simpa only [prev,next] using e
    have ilast : i=Fin.last k := Fin.ext (by change i.val=k;omega)
    have jfirst : j=0 := Fin.ext (by rw [show i.val+1=k+1 by omega,Nat.mod_self] at step;exact step)
    have start : P.path.vertex (0 : Fin (k+1))=x := P.path.first
    rw [ilast,jfirst,P.path.last,start]
    exact closed⟩
  have rimUsed (i : Fin (k+1)) : R.vertices i∈(if i.val%2=0 then H else L) := P.on i
  have rimD {z : Fin n} (zH : z∈H) (hit : z∈Set.range R.vertices) : z∈D := by
    obtain ⟨i,rfl⟩ := hit
    by_cases even : i.val%2=0
    · exact on_used P 0 (by decide) even
    exact (Finset.disjoint_left.mp apart zH (by simpa only [even,ite_false] using rimUsed i)).elim
  have contained : Set.range R.vertices ⊆ (↑(H∪L) : Set (Fin n)) := by
    rintro z ⟨i,rfl⟩
    by_cases even : i.val%2=0
    · exact Finset.mem_union_left _ (by simpa only [even,ite_true] using rimUsed i)
    exact Finset.mem_union_right _ (by simpa only [even,ite_false] using rimUsed i)
  have spin (i : Fin (k+1)) (s t : Nat) (one : s+t=k+1) : cycleStep (cycleStep i s) t=i := by
    rw [cycleStep_add,one]
    apply Fin.ext
    change (i.val+(k+1))%(k+1)=i.val
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  have parity (i : Fin (k+1)) (s : Nat) : (cycleStep i s).val%2=(i.val+s)%2 := by
    change ((i.val+s)%(k+1))%2=(i.val+s)%2
    exact Nat.mod_mod_of_dvd _ ⟨d,size⟩
  have noExit (v : Fin n) (vL : v∈L) {u : Fin n} (uD : u∈D) (uv : G.adj u v=true) :
      row G H v⊆D := by
    intro z hz
    obtain ⟨zH,vz⟩ := Finset.mem_filter.mp hz
    by_contra zClear
    have zr : z∉Set.range R.vertices := fun hit=>zClear (rimD zH hit)
    by_cases vR : v∈Set.range R.vertices
    · obtain ⟨i,rfl⟩ := vR
      have iOdd : i.val%2≠0 := by
        intro even
        exact Finset.disjoint_left.mp apart (by simpa only [even,ite_true] using rimUsed i) vL
      let j := cycleStep i 1
      have jEven : j.val%2=0 := by dsimp [j];rw [parity];omega
      have jH : R.vertices j∈H := by simpa only [jEven,ite_true] using rimUsed j
      obtain ⟨Q⟩ := rim G R (by omega : k<k+1) (Or.inl (spin i 1 k (by omega)) :
        cycleStep j k=i ∨ cycleStep i k=j)
      let E := append Q zr vz
      exact free _ jH z zH ⟨size ▸ (⟨E.path,fun l=>by
        rcases E.contained l with eq|member
        · exact eq.symm ▸ Finset.mem_union_left _ zH
        exact contained member⟩ : On (relation G) (k+1) (R.vertices j) z (↑(H∪L) : Set (Fin n)))⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp uD
    let i := atParity 0 (by decide) j
    let b := cycleStep i 2
    have iEven : i.val%2=0 := by dsimp [i];change (2*j.val+0)%2=0;omega
    have bEven : b.val%2=0 := by dsimp [b];rw [parity];omega
    have bH : R.vertices b∈H := by simpa only [bEven,ite_true] using rimUsed b
    obtain ⟨Q⟩ := rim G R (by omega : k-1<k+1) (Or.inl (spin i 2 (k-1) (by omega)) :
      cycleStep b (k-1)=i ∨ cycleStep i (k-1)=b)
    let E := append Q vR uv
    have zV : z∉insert v (Set.range R.vertices) := by
      intro hit
      rcases hit with eq|member
      · exact Finset.disjoint_left.mp apart zH (eq.symm ▸ vL)
      exact zr member
    let W := append E zV vz
    have run : k-1+1+1=2*d := by omega
    exact free _ bH z zH ⟨run ▸ (⟨W.path,fun l=>by
      rcases W.contained l with eq|(eq|member)
      · exact eq.symm ▸ Finset.mem_union_left _ zH
      · exact eq.symm ▸ Finset.mem_union_right _ vL
      exact contained member⟩ : On (relation G) (k-1+1+1) (R.vertices b) z (↑(H∪L) : Set (Fin n)))⟩
  have leftRows (u : Fin n) (uD : u∈D) : row G L u=B := by
    ext v
    constructor
    · intro edge
      obtain ⟨vL,uv⟩ := Finset.mem_filter.mp edge
      have full := subset v vL (noExit v vL uD uv)
      have xRow : x∈row G H v := full.symm ▸ here
      have xv := (Finset.mem_filter.mp xRow).2
      exact Finset.mem_filter.mpr ⟨vL,(G.symm _ _).trans xv⟩
    intro edge
    obtain ⟨vL,xv⟩ := Finset.mem_filter.mp edge
    have full := subset v vL (noExit v vL here xv)
    have uRow : u∈row G H v := full.symm ▸ uD
    have vu := (Finset.mem_filter.mp uRow).2
    exact Finset.mem_filter.mpr ⟨vL,(G.symm _ _).trans vu⟩
  have rightRows (v : Fin n) (vB : v∈B) : row G H v=D := by
    obtain ⟨vL,xv⟩ := Finset.mem_filter.mp vB
    exact subset v vL (noExit v vL here xv)
  exact ⟨⟨D,B,dSub,Finset.filter_subset _ _,here,dCount,dl x first,leftRows,rightRows⟩⟩

theorem returns (apart : Disjoint H L) (d : Nat)
    (dl : ∀ u∈H,d≤(row G L u).card) (dr : ∀ u∈L,d≤(row G H u).card)
    (q : Nat) (fit : q < 2*d) {x : Fin n} (target : x∈(if q%2=0 then H else L)) :
    ∃ u∈H,Nonempty (On (relation G) q u x (↑(H∪L) : Set (Fin n))) := by
  by_cases even : q%2=0
  · obtain ⟨u,⟨P⟩⟩ := recruit apart d dl dr (by simpa only [even,ite_true] using target) q fit
    have last : u∈H := by simpa only [P.path.last,Fin.val_last,even,ite_true] using P.on (Fin.last q)
    refine ⟨u,last,⟨⟨P.path.reverse,fun i=>?_⟩⟩⟩
    have touch := P.on i.rev
    change P.path.vertex i.rev∈H∪L
    split at touch
    · exact Finset.mem_union_left _ touch
    exact Finset.mem_union_right _ touch
  obtain ⟨u,⟨P⟩⟩ := recruit apart.symm d dr dl (by simpa only [even,ite_false] using target) q fit
  have last : u∈H := by simpa only [P.path.last,Fin.val_last,even,ite_false] using P.on (Fin.last q)
  refine ⟨u,last,⟨⟨P.path.reverse,fun i=>?_⟩⟩⟩
  have touch := P.on i.rev
  change P.path.vertex i.rev∈H∪L
  split at touch
  · exact Finset.mem_union_right _ touch
  exact Finset.mem_union_left _ touch

#print axioms component
#print axioms returns
end Erdos556External.C13SmallCliqueAlternatingCore
