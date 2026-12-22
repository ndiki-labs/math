module
import all C8ExteriorPathBudget

/-! Christian Hissibini, private. Charge the high-contact part of the
actual exterior by its forbidden path length, retaining the old charge
for the edges incident to the remaining vertices. -/
namespace Erdos556External.C8ExteriorProfileCuts
open RamseyC9 ExteriorBlockReduction C8ExteriorProfile
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def requiredLength (m k : Nat) : Nat := max 1 (m+2-3*k)

def fee (m k : Nat) (xs : List Nat) : Nat :=
  let selected := xs.filter (fun v=>decide (k≤v))
  edgeBudget m xs-edgeBudget m selected+(requiredLength m k-1)*selected.length/2

private theorem append (m : Nat) (xs ys : List Nat) :
    edgeBudget m (xs++ys)=edgeBudget m xs+edgeBudget m ys+
      (xs.map (fun a=>ys.countP (compatible m a))).sum := by
  induction xs with
  | nil => simp [edgeBudget]
  | cons a rest ih =>
    simp only [List.cons_append,edgeBudget,List.countP_append,List.map_cons,List.sum_cons,ih]
    omega

private theorem mapped_sum_le {α : Type} (xs : List α) (p q : α → Nat)
    (dominates : ∀ a∈xs,p a≤q a) : (xs.map p).sum≤(xs.map q).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a rest ih =>
    exact Nat.add_le_add (dominates a (by simp))
      (ih (fun v mem=>dominates v (List.mem_cons_of_mem _ mem)))

theorem actual {n m k : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 3≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (out : List (Fin n)) (nd : out.Nodup)
    (away : ∀ x∈out,∀ i,x≠f i) (positive : 1≤k) :
    G.edgeCountIn out≤fee m k (normal (out.map (G.neighbourCountOn f))) := by
  classical
  let count := G.neighbourCountOn f
  let D := out.filter (fun v=>decide (k≤count v))
  let W := out.filter (fun v=>decide (count v<k))
  let len := requiredLength m k
  have dMem (v : Fin n) : v∈D ↔ v∈out ∧ k≤count v := by simp [D]
  have wMem (v : Fin n) : v∈W ↔ v∈out ∧ count v<k := by simp [W]
  have dNd : D.Nodup := nd.filter _
  have wNd : W.Nodup := nd.filter _
  have perm : out.Perm (W++D) := by
    have together : (W++D).Nodup := List.nodup_append.mpr ⟨wNd,dNd,by
      intro x xs y ys eq
      have low := ((wMem x).mp xs).2
      have high := ((dMem y).mp ys).2
      rw [←eq] at high
      omega⟩
    apply (List.perm_ext_iff_of_nodup nd together).mpr
    intro v
    rw [List.mem_append,wMem,dMem]
    constructor
    · intro mem
      by_cases high : k≤count v
      · exact Or.inr ⟨mem,high⟩
      exact Or.inl ⟨mem,by omega⟩
    rintro (⟨mem,_⟩|⟨mem,_⟩) <;> exact mem
  have pos : 1≤len := le_max_left _ _
  have shop : len+1≤m := by
    unfold len requiredLength
    have bound : m+2-3*k+1≤m := by omega
    by_cases h : m+2-3*k≤1
    · rw [max_eq_left h];omega
    rw [max_eq_right (by omega)];omega
  have off : m<2*k+k+(len-1) := by
    have bound : m+2-3*k≤len := le_max_right _ _
    omega
  have pathCut : 2*G.edgeCountIn D≤(len-1)*D.length :=
    C8ExteriorPathBudget.actual G D dNd pos (by
      intro u v P all
      have uMem : u∈D := P.first ▸ all 0
      have vMem : v∈D := P.last ▸ all (Fin.last len)
      exact C8Order23Geometry.prohibit G f lo once rim longest P pos shop
        (fun j i=>away _ ((dMem _).mp (all j)).1 i)
        ((dMem _).mp uMem).2 ((dMem _).mp vMem).2 ⟨positive,positive⟩ off)
  have lowCut := C8ExteriorProfile.counted G f lo once rim longest W
    (fun w mem=>away _ ((wMem w).mp mem).1)
  have across (w : Fin n) (wm : w∈W) :
      G.degreeIn D w≤(D.map count).countP (compatible m (count w)) := by
    rw [List.countP_map]
    apply List.countP_mono_left
    intro v vm edge
    have adj : G.Adj w v := of_decide_eq_true edge
    have wOut := away _ ((wMem w).mp wm).1
    have vOut := away _ ((dMem v).mp vm).1
    have first := G.adjacent_exterior_contacts_bound f lo once rim longest w v wOut vOut adj
    have second := G.adjacent_exterior_contacts_bound f lo once rim longest v w vOut wOut (G.symmetric adj)
    exact decide_eq_true ⟨first,by change 2*count v+count w≤m at second;omega⟩
  have acrossSum := mapped_sum_le W _ _ across
  let xs := normal (out.map count)
  have same : (D.map count).Perm (xs.filter (fun v=>decide (k≤v))) := by
    have sorted := (normal_perm (out.map count)).filter (fun v=>decide (k≤v))
    have filtered : (List.map count out).filter (fun v=>decide (k≤v))=D.map count := by
      simp [D,List.filter_map,Function.comp_def]
    rw [filtered] at sorted
    exact sorted.symm
  have old : (out.map count).Perm ((W.map count)++D.map count) := by
    have h := perm.map count
    simpa only [List.map_append] using h
  have part := edge_budget_perm m ((normal_perm (out.map count)).trans old)
  rw [append] at part
  have crossShape : (W.map (fun w=>(D.map count).countP (compatible m (count w)))).sum=
      ((W.map count).map fun a=>(D.map count).countP (compatible m a)).sum := by rw [List.map_map];rfl
  rw [crossShape] at acrossSum
  let crossingCharge := ((W.map count).map fun a=>(D.map count).countP (compatible m a)).sum
  change (W.map (G.degreeIn D)).sum≤crossingCharge at acrossSum
  change edgeBudget m xs=edgeBudget m (W.map count)+edgeBudget m (D.map count)+crossingCharge at part
  change G.edgeCountIn W≤edgeBudget m (W.map count) at lowCut
  have upper := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_append] at upper
  change G.edgeCountIn out=G.edgeCountIn W+G.edgeCountIn D+(W.map (G.degreeIn D)).sum at upper
  have paidInside : G.edgeCountIn D≤(len-1)*D.length/2 := by omega
  have replace := edge_budget_perm m same
  have lenD : D.length=(xs.filter (fun v=>decide (k≤v))).length := by
    have eq := same.length_eq
    rwa [List.length_map] at eq
  unfold fee
  change G.edgeCountIn out≤edgeBudget m xs-
    edgeBudget m (xs.filter (fun v=>decide (k≤v)))+
      (len-1)*(xs.filter (fun v=>decide (k≤v))).length/2
  rw [←replace,←lenD]
  omega

#print axioms actual
end Erdos556External.C8ExteriorProfileCuts
