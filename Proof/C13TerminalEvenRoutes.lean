module
import all C13BipartiteThreePath
import all Erdos556.DistinctRepresentatives

/-! Christian Hissibini, private. Even returns in the actual terminal
bipartite graph. The first and last gap use two preallocated distinct
vertices, then the internal gaps are completed on the same shore. -/
namespace Erdos556External.C13TerminalEvenRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open Erdos556
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem reserve {V : Type} [DecidableEq V] {k : Nat}
    (choices : Fin k→Finset V) (left right : Fin k) (apart : left≠right)
    (twoLeft : 2≤(choices left).card) (twoRight : 2≤(choices right).card)
    (room : ∀ i,i≠left → i≠right → k≤(choices i).card) :
    ∃ b : Fin k→V,Function.Injective b ∧ ∀ i,b i∈choices i := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<(choices left).card)
  have remains : ((choices right).erase x).Nonempty := by
    apply Finset.card_pos.mp
    by_cases yes : x∈choices right
    · rw [Finset.card_erase_of_mem yes]
      omega
    rw [Finset.erase_eq_of_notMem yes]
    omega
  obtain ⟨y,hy'⟩ := remains
  obtain ⟨different,hy⟩ := Finset.mem_erase.mp hy'
  let fixed (i : Fin k) : Option V := if i=left then some x else if i=right then some y else none
  have fixedDistinct (i j : Fin k) (a : V)
      (hi : fixed i=some a) (hj : fixed j=some a) : i=j := by
    by_cases il : i=left <;> by_cases ir : i=right <;>
      by_cases jl : j=left <;> by_cases jr : j=right <;>
        simp_all [fixed]
  have fixedMember (i : Fin k) (a : V) (hi : fixed i=some a) :
      a∈(choices i).toList := by
    by_cases il : i=left
    · have eq : x=a := by simpa [fixed,il] using hi
      rw [il,←eq]
      exact Finset.mem_toList.mpr hx
    by_cases ir : i=right
    · have eq : y=a := by simpa [fixed,apart.symm,il,ir] using hi
      rw [ir,←eq]
      exact Finset.mem_toList.mpr hy
    simp [fixed,il,ir] at hi
  have unfixed (i : Fin k) (free : fixed i=none) : k≤(choices i).toList.length := by
    have il : i≠left := by
      intro eq
      simp [fixed,eq] at free
    have ir : i≠right := by
      intro eq
      simp [fixed,apart.symm,eq] at free
    simpa using room i il ir
  obtain ⟨b,once,belongs,_⟩ := DistinctRepresentatives.selectWithFixed k
    (fun i=>(choices i).toList) fixed (fun i=>(choices i).nodup_toList) fixedDistinct fixedMember unfixed
  exact ⟨b,once,fun i=>Finset.mem_toList.mp (belongs i)⟩

private def allocated {n k : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (a : Fin (k+1)→Fin n) (once : Function.Injective a)
    (shore : ∀ i,a i∈side part c) (b : Fin k→Fin n) (distinct : Function.Injective b)
    (opposite : ∀ i,b i∈side part (!c))
    (links : ∀ i,G.Adj (a i.castSucc) (b i) ∧ G.Adj (b i) (a i.succ)) :
    G.SimplePath (2*k) (a 0) (a (Fin.last k)) := by
  let labels : Fin (2*k+1)→Fin n := fun i=>
    if even : i.val%2=0 then a ⟨i.val/2,by have := i.isLt;omega⟩
    else b ⟨i.val/2,by have := i.isLt;omega⟩
  have aAt (i : Fin (2*k+1)) (even : i.val%2=0) :
      labels i=a ⟨i.val/2,by have := i.isLt;omega⟩ := dite_eq_left even
  have bAt (i : Fin (2*k+1)) (odd : i.val%2≠0) :
      labels i=b ⟨i.val/2,by have := i.isLt;omega⟩ := dite_eq_right odd
  have apart (i : Fin (k+1)) (j : Fin k) : a i≠b j := by
    intro eq
    have left := (member part c _).mp (shore i)
    have right := (member part (!c) _).mp (opposite j)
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
    have uses := links j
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
  exact ⟨labels,unique,first,last,consecutive⟩

theorem actual_from_degree_sums {n k : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (many : 2≤k) (a : Fin (k+1)→Fin n) (once : Function.Injective a)
    (inSide : ∀ i,a i∈side part c)
    (ordered : ∀ i : Fin k, (side part (!c)).card+
        (if i.val=0 ∨ i.val=k-1 then 2 else k) ≤
      G.degreeIn (sideList part (!c)) (a i.castSucc)+G.degreeIn (sideList part (!c)) (a i.succ)) :
    Nonempty (G.SimplePath (2*k) (a 0) (a (Fin.last k))) := by
  classical
  let first : Fin k := ⟨0,by omega⟩
  let last : Fin k := ⟨k-1,by omega⟩
  let choices (i : Fin k) :=
    neighbors G part c (a i.castSucc)∩neighbors G part c (a i.succ)
  have spread : first≠last := by
    intro eq
    have zeros : 0=k-1 := congrArg Fin.val eq
    omega
  have widths (i : Fin k) :
      (if i.val=0 ∨ i.val=k-1 then 2 else k)≤(choices i).card := by
    let X := neighbors G part c (a i.castSucc)
    let Y := neighbors G part c (a i.succ)
    have fits : X∪Y⊆side part (!c) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hy
      · exact (neighbors_spec.mp hx).1
      exact (neighbors_spec.mp hy).1
    have cap := Finset.card_le_card fits
    have sum := Finset.card_union_add_card_inter X Y
    have meet : (X∩Y).card=(choices i).card := rfl
    have left : X.card=G.degreeIn (sideList part (!c)) (a i.castSucc) := neighbors_card G part c _
    have right : Y.card=G.degreeIn (sideList part (!c)) (a i.succ) := neighbors_card G part c _
    have due := ordered i
    omega
  have leftRoom : 2≤(choices first).card := by simpa [first] using widths first
  have rightRoom : 2≤(choices last).card := by simpa [last] using widths last
  have middle (i : Fin k) (l : i≠first) (r : i≠last) : k≤(choices i).card := by
    have il : i.val≠0 := fun eq=>l (Fin.ext eq)
    have ir : i.val≠k-1 := fun eq=>r (Fin.ext eq)
    simpa [il,ir] using widths i
  obtain ⟨b,injective,certified⟩ := reserve choices first last spread leftRoom rightRoom middle
  have differentShore (i : Fin k) : b i∈side part (!c) :=
    (neighbors_spec.mp (Finset.mem_inter.mp (certified i)).1).1
  have edges (i : Fin k) : G.Adj (a i.castSucc) (b i) ∧ G.Adj (b i) (a i.succ) := by
    obtain ⟨left,right⟩ := Finset.mem_inter.mp (certified i)
    exact ⟨(neighbors_spec.mp left).2,G.symmetric (neighbors_spec.mp right).2⟩
  exact ⟨allocated G part c a once inSide b injective differentShore edges⟩

theorem from_shore_pool {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (j : Nat) (positive : 1≤j) (x last : Fin n)
    (xSide : x∈side part c) (lastSide : last∈side part c) (different : x≠last)
    (P : Finset (Fin n)) (large : j≤P.card)
    (inside : P⊆side part c) (fresh : ∀ v∈P,v≠x ∧ v≠last)
    (initial : ∀ v∈P,(side part (!c)).card+2 ≤
      G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) v)
    (ends : ∀ v∈P,(side part (!c)).card+2 ≤
      G.degreeIn (sideList part (!c)) v+G.degreeIn (sideList part (!c)) last)
    (internal : ∀ u∈P,∀ v∈P,(side part (!c)).card+(j+1) ≤
      G.degreeIn (sideList part (!c)) u+G.degreeIn (sideList part (!c)) v) :
    Nonempty (G.SimplePath (2*(j+1)) x last) := by
  classical
  let labels := P.equivFin.symm
  let index (i : Fin j) : Fin P.card := ⟨i.val,i.isLt.trans_le large⟩
  let m (i : Fin j) : Fin n := (labels (index i)).val
  have selected (i : Fin j) : m i∈P := (labels (index i)).property
  have unique : Function.Injective m := by
    intro u v eq
    apply Fin.ext
    exact congrArg (fun t : Fin P.card=>t.val) (labels.injective (Subtype.ext eq))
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
  have reserves (i : Fin (j+1)) : (side part (!c)).card+
      (if i.val=0 ∨ i.val=j+1-1 then 2 else j+1) ≤
      G.degreeIn (sideList part (!c)) (a i.castSucc)+G.degreeIn (sideList part (!c)) (a i.succ) := by
    have bound := i.isLt
    by_cases low : i.val=0
    · have goesFirst : i.castSucc=0 := Fin.ext low
      have inP : a i.succ∈P := middle _ (by change i.val+1≠0;omega)
        (by change i.val+1≠j+1;omega)
      rw [if_pos (.inl low),goesFirst,first]
      exact initial _ inP
    have inP : a i.castSucc∈P := middle _ low (by change i.val≠j+1;omega)
    by_cases high : i.val=j
    · have goesLast : i.succ=Fin.last (j+1) := Fin.ext (by
        change i.val+1=j+1
        omega)
      rw [if_pos (.inr (by omega)),goesLast,lastAt]
      exact ends _ inP
    have nextInside : a i.succ∈P := middle _ (by change i.val+1≠0;omega)
      (by change i.val+1≠j+1;omega)
    rw [if_neg (by omega)]
    exact internal _ inP _ nextInside
  have path := actual_from_degree_sums G part c (by omega) a injective stays reserves
  simpa only [first,lastAt] using path

set_option pp.fullNames true in
#check @from_shore_pool
#print axioms from_shore_pool
#print axioms actual_from_degree_sums

end Erdos556External.C13TerminalEvenRoutes
