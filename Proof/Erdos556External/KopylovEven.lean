module
public meta import Lean.PrivateName
import all Erdos556External.KopylovOdd
import Lean

/-! Private necessary even-threshold circumference bound, Christian Hissibini.
NOT an exact-C_(2k)-free edge theorem. No new Ramsey interval claimed.
Prior sources stay unchanged; generic proved path/clique/convexity facts
are reused at their exact types. DRAFT until kernel/type/axiom gates pass. -/
namespace Erdos556External.KopylovEven
open RamseyC9 ThresholdSaturation KopylovBudget
open scoped Classical
set_option autoImplicit false

macro "kopylovFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.KopylovCore name.getId))
macro "budgetFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.KopylovBudget name.getId))
variable {n : Nat}

theorem even_core_budget {m : Nat} (G : Graph n) (two : 2 ≤ m) (large : 2*m ≤ n)
    (connected : G.IsTwoConnected) (saturated : Saturated G (2*m))
    (avoid : ¬ G.HasCycleAtLeast (2*m))
    (core : G.DegreeCore (m-1) (List.finRange n)) (nonempty : core.vertices ≠ []) :
    ∃ r,m+1 ≤ r ∧ r ≤ 2*m-2 ∧
      G.edgeCount ≤ Nat.choose r 2+(2*m-r)*(n-r) := by
  classical
  let X := core.vertices
  let r := X.length
  have clique : ∀ u ∈ X,∀ v ∈ X,u ≠ v → G.Adj u v := by
    intro u hu v hv different
    apply Classical.byContradiction
    intro missing
    exact avoid ((kopylovFact% Erdos556External.KopylovCore.dense_nonadjacent_cycle) (by omega) connected saturated core.nodup core.nodup
      ⟨u,v,hu,hv,different,missing⟩ (by
        intro x y h
        have left := core.min_degree x h.1
        have right := core.min_degree y h.2.1
        omega))
  obtain ⟨a,member⟩ := List.exists_mem_of_ne_nil X nonempty
  have lower : m+1 ≤ r := by
    have degree : m-1 < G.degreeIn X a := core.min_degree a member
    have cap := G.degreeIn_le_pred_length member
    change G.degreeIn X a ≤ r-1 at cap
    omega
  have weakUpper : r ≤ 2*m-1 := by
    apply Nat.le_of_not_lt
    intro big
    obtain ⟨length,threshold,vertices,distinct,edges⟩ := (kopylovFact% Erdos556External.KopylovCore.clique_cycle) G X core.nodup (by omega) clique
    exact avoid ⟨length,by omega,vertices,distinct,edges⟩
  obtain ⟨smaller⟩ := G.exists_degreeCore (2*m-r) (List.finRange n) (List.nodup_finRange n)
  have Xsubset : X ⊆ smaller.vertices := smaller.keeps X core.nodup core.subset (by
    intro u hu
    have degree : m-1 < G.degreeIn X u := core.min_degree u hu
    omega)
  have Ysubset : smaller.vertices ⊆ X := by
    intro u hu
    apply Classical.byContradiction
    intro outside
    have missing : ∃ a b,(kopylovFact% Erdos556External.KopylovCore.NonadjacentEnds) G X smaller.vertices a b := by
      apply Classical.byContradiction
      intro none
      have minimum : ∀ v ∈ smaller.vertices,m-1 < G.degreeIn smaller.vertices v := by
        intro v hv
        have monotone : G.degreeIn X v ≤ G.degreeIn smaller.vertices v :=
          G.degreeIn_le_of_subset core.nodup Xsubset v
        by_cases inside : v ∈ X
        · have degree : m-1 < G.degreeIn X v := core.min_degree v inside
          omega
        · have all : ∀ y ∈ X,G.Adj v y := by
            intro y hy
            apply Classical.byContradiction
            intro noEdge
            exact none ⟨y,v,hy,hv,fun same => inside (same ▸ hy),fun edge => noEdge (G.symmetric edge)⟩
          have full : G.degreeIn X v=r := (kopylovFact% Erdos556External.KopylovCore.full_degree) G X v all
          omega
      exact outside (core.keeps _ smaller.nodup smaller.subset minimum hu)
    exact avoid ((kopylovFact% Erdos556External.KopylovCore.dense_nonadjacent_cycle) (by omega) connected saturated core.nodup smaller.nodup missing (by
      intro x y h
      have degree : G.degreeIn X x=r-1 := (kopylovFact% Erdos556External.KopylovCore.clique_degree) G h.1 core.nodup clique
      have minimum := smaller.min_degree y h.2.1
      change 2*m ≤ G.degreeIn X x+G.degreeIn smaller.vertices y
      omega))
  have upper : r ≤ 2*m-2 := by
    apply Nat.le_of_not_lt
    intro full
    have cutoff : 2*m-r=1 := by omega
    have all : List.finRange n ⊆ X := by
      intro u hu
      apply Ysubset
      apply smaller.keeps _ (List.nodup_finRange _) (fun _ h => h) _ hu
      intro v _
      rw [cutoff]
      exact (kopylovFact% Erdos556External.KopylovCore.minimum_two) connected v
    have size := (List.nodup_finRange n).length_le_of_subset all
    simp only [List.length_finRange] at size
    change n ≤ r at size
    omega
  have perm := (List.perm_ext_iff_of_nodup core.nodup smaller.nodup).mpr
    (fun u => ⟨fun h => Xsubset h,fun h => Ysubset h⟩)
  have lengths := perm.length_eq.symm
  have counts := G.edgeCountIn_perm perm.symm
  have bound := smaller.budget
  rw [G.edgeCountIn_finRange,List.length_finRange,counts,lengths] at bound
  have complete : G.edgeCountIn X ≤ Nat.choose r 2 := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound) G X
  exact ⟨r,lower,upper,Nat.le_trans bound (Nat.add_le_add_right complete _)⟩

private theorem curve_eq (n k s : Int) :
    (budgetFact% Erdos556External.KopylovBudget.curve) n k s=
      3*s*s+(2*n-4*k+1)*s+k*(k-1) := rfl

private theorem endpoint_even (m n r : Nat) (three : 3≤m) (large : 2*m≤n)
    (lower : m+1≤r) (upper : r≤2*m-2) :
    value n r (2*m-r) ≤ max (value n (m+1) (m-1)) (value n (2*m-2) 2) := by
  let s:=2*m-r
  have sBounds : 2≤s ∧ s≤m-1 := by omega
  have sCast : (s:Int)=2*(m:Int)-(r:Int) := by
    dsimp only [s]
    rw [Nat.cast_sub (by omega : r≤2*m)]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
  have predecessor : ((m-1:Nat):Int)=(m:Int)-1 := by omega
  have rCast : ((2*m-2:Nat):Int)=2*(m:Int)-2 := by
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
  have current := (budgetFact% Erdos556External.KopylovBudget.value_double) n r s (by omega) (by omega)
  have first := (budgetFact% Erdos556External.KopylovBudget.value_double) n (m+1) (m-1) (by omega) (by omega)
  have last := (budgetFact% Erdos556External.KopylovBudget.value_double) n (2*m-2) 2 (by omega) (by omega)
  have currentCurve : 2*(value n r s:Int)=(budgetFact% Erdos556External.KopylovBudget.curve) n (2*(m:Int)) s := by
    rw [current,sCast]
    rw [curve_eq]
    ring
  have firstCurve : 2*(value n (m+1) (m-1):Int)=(budgetFact% Erdos556External.KopylovBudget.curve) n (2*(m:Int)) ((m:Int)-1) := by
    rw [first,predecessor]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [curve_eq]
    ring
  have lastCurve : 2*(value n (2*m-2) 2:Int)=(budgetFact% Erdos556External.KopylovBudget.curve) n (2*(m:Int)) 2 := by
    rw [last,rCast]
    rw [curve_eq]
    ring
  rcases (budgetFact% Erdos556External.KopylovBudget.curve_endpoints)
      n (2*(m:Int)) ((m:Int)-1) s (by omega) (by omega) with left|right
  · have bound : value n r s≤value n (2*m-2) 2 := by omega
    exact Nat.le_trans bound (Nat.le_max_right _ _)
  · have bound : value n r s≤value n (m+1) (m-1) := by omega
    exact Nat.le_trans bound (Nat.le_max_left _ _)

private theorem empty_even (m n : Nat) (three : 3≤m) (large : 2*m≤n) :
    RamseyC9.deletionBudget (m-1) n ≤ value n (m+1) (m-1) := by
  rw [deletion_budget_endpoint (m-1) n (by omega) (by omega)]
  have smaller := (budgetFact% Erdos556External.KopylovBudget.value_double) n (m-1) (m-1) (by omega) (by omega)
  have larger := (budgetFact% Erdos556External.KopylovBudget.value_double) n (m+1) (m-1) (by omega) (by omega)
  have predecessor : ((m-1:Nat):Int)=(m:Int)-1 := by omega
  have difference : 2*(value n (m+1) (m-1):Int)=2*(value n (m-1) (m-1):Int)+2 := by
    rw [smaller,larger,predecessor]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  omega

theorem kopylov_even {n m : Nat} (G : Graph n) (three : 3≤m) (large : 2*m≤n)
    (connected : G.IsTwoConnected) (avoid : ¬G.HasCycleAtLeast (2*m)) :
    G.edgeCount≤max (Nat.choose (m+1) 2+(m-1)*(n-m-1))
      (Nat.choose (2*m-2) 2+2*(n-2*m+2)) := by
  obtain ⟨H,sub,edgeMono,connectedH,avoidH,saturated⟩ :=
    exists_two_connected_saturated_extension G (by omega) connected avoid
  obtain ⟨core⟩ := H.exists_degreeCore (m-1) (List.finRange n) (List.nodup_finRange n)
  have bound : H.edgeCount≤max (value n (m+1) (m-1)) (value n (2*m-2) 2) := by
    by_cases empty : core.vertices=[]
    · have budget := core.refined_budget
      simp only [empty,Graph.edgeCountIn,List.length_nil,List.length_finRange,
        deletionBudget,Nat.add_zero,Nat.zero_add,H.edgeCountIn_finRange] at budget
      exact Nat.le_trans budget (Nat.le_trans (empty_even m n three large) (Nat.le_max_left _ _))
    · obtain ⟨r,lower,upper,budget⟩ := even_core_budget H (by omega) large connectedH saturated avoidH core empty
      exact Nat.le_trans budget (endpoint_even m n r three large lower upper)
  have first : n-(m+1)=n-m-1 := by omega
  have second : n-(2*m-2)=n-2*m+2 := by omega
  simpa only [value,first,second] using Nat.le_trans edgeMono bound

#check kopylov_even
#print axioms kopylov_even
end Erdos556External.KopylovEven
