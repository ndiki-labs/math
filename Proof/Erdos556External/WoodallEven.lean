module
public meta import Lean.PrivateName
import all Erdos556External.KopylovEven
import all Erdos556External.ExteriorStrictQuarter

/-! Private necessary small-order circumference cap, Christian Hissibini.
This is NOT the bound for absence of only the exact even cycle. Actual
blocks are recruited. The near-quarter and bipartite transfers stay open.
DRAFT until actual compilation, independent kernel/type/axiom gates pass. -/
namespace Erdos556External.WoodallEven
open RamseyC9 ExteriorPotential KopylovBudget
open scoped Classical
set_option autoImplicit false

macro "potentialFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorPotential name.getId))
macro "blockFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorBlockReduction name.getId))
macro "quarterFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorStrictQuarter name.getId))

def cap (c t : Nat) : Nat :=
 if t≤c then triangle t else if t≤2*c then triangle c+triangle (t-c)
 else 2*triangle c+triangle (t-2*c)

private theorem cap_zero (c : Nat) : cap c 0=0 := by simp [cap,triangle]

private theorem cap_mono (c a b : Nat) (ordered : a≤b) : cap c a≤cap c b := by
  by_cases aSmall : a≤c
  · by_cases bSmall : b≤c
    · simpa only [cap,if_pos aSmall,if_pos bSmall] using
        (potentialFact% Erdos556External.ExteriorPotential.triangle_mono) ordered
    · have below := (potentialFact% Erdos556External.ExteriorPotential.triangle_mono) aSmall
      by_cases bMiddle : b≤2*c
      · simp only [cap,if_pos aSmall,if_neg bSmall,if_pos bMiddle];omega
      · simp only [cap,if_pos aSmall,if_neg bSmall,if_neg bMiddle];omega
  · have bLarge : ¬b≤c := by omega
    by_cases aMiddle : a≤2*c
    · by_cases bMiddle : b≤2*c
      · have below := (potentialFact% Erdos556External.ExteriorPotential.triangle_mono)
          (show a-c≤b-c by omega)
        simp only [cap,if_neg aSmall,if_neg bLarge,if_pos aMiddle,if_pos bMiddle]
        omega
      · have below := (potentialFact% Erdos556External.ExteriorPotential.triangle_mono)
          (show a-c≤c by omega)
        simp only [cap,if_neg aSmall,if_neg bLarge,if_pos aMiddle,if_neg bMiddle]
        omega
    · have bTop : ¬b≤2*c := by omega
      have below := (potentialFact% Erdos556External.ExteriorPotential.triangle_mono)
        (show a-2*c≤b-2*c by omega)
      simp only [cap,if_neg aSmall,if_neg bLarge,if_neg aMiddle,if_neg bTop]
      omega

private theorem cap_add (c a b : Nat) (room : a+b≤2*c+1) :
    cap c a+cap c b≤cap c (a+b) := by
  have smallLarge (x y : Nat) (xSmall : x≤c) (yLarge : c<y)
      (total : x+y≤2*c+1) : cap c x+cap c y≤cap c (x+y) := by
    by_cases yMiddle : y≤2*c
    · have yNotSmall : ¬y≤c := by omega
      have sumNotSmall : ¬x+y≤c := by omega
      by_cases sumMiddle : x+y≤2*c
      · have same : x+y-c=x+(y-c) := by omega
        have expansion := (potentialFact% Erdos556External.ExteriorPotential.triangle_add) x (y-c)
        simp only [cap,if_pos xSmall,if_neg yNotSmall,if_neg sumNotSmall,
          if_pos yMiddle,if_pos sumMiddle,same]
        omega
      · have comparison := (potentialFact% Erdos556External.ExteriorPotential.bounded_pair)
          xSmall (show y-c≤c by omega) (show c≤x+(y-c) by omega)
        have same : x+(y-c)-c=x+y-2*c := by omega
        rw [same] at comparison
        simp only [cap,if_pos xSmall,if_neg yNotSmall,if_neg sumNotSmall,
          if_pos yMiddle,if_neg sumMiddle]
        omega
    · have zero : x=0 := by omega
      subst x
      simp only [cap_zero,Nat.zero_add]
      exact Nat.le_refl _
  by_cases aSmall : a≤c
  · by_cases bSmall : b≤c
    · have sumMiddle : a+b≤2*c := by omega
      by_cases sumSmall : a+b≤c
      · have expansion := (potentialFact% Erdos556External.ExteriorPotential.triangle_add) a b
        simp only [cap,if_pos aSmall,if_pos bSmall,if_pos sumSmall]
        omega
      · have comparison := (potentialFact% Erdos556External.ExteriorPotential.bounded_pair)
          aSmall bSmall (by omega : c≤a+b)
        simpa only [cap,if_pos aSmall,if_pos bSmall,if_neg sumSmall,if_pos sumMiddle] using comparison
    · exact smallLarge a b aSmall (by omega) room
  · have bSmall : b≤c := by omega
    have reverse := smallLarge b a bSmall (by omega) (by omega)
    simpa only [Nat.add_comm] using reverse

private theorem triangle_double_int (t : Nat) :
    2*(triangle t:Int)=(t:Int)*((t:Int)+1) := by
  have equality := congrArg (fun x : Nat => (x:Int))
    ((potentialFact% Erdos556External.ExteriorPotential.triangle_double) t)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using equality

private theorem cap_double_middle (k n : Nat) (three : 3≤k) (large : 2*k≤n) (upper : n≤4*k-3) :
    2*(cap (2*k-2) (n-1):Int)=
      8*(k:Int)*(k:Int)-12*(k:Int)+4+(n:Int)*(n:Int)+(3-4*(k:Int))*(n:Int) := by
  have first : ¬n-1≤2*k-2 := by omega
  have second : n-1≤2*(2*k-2) := by omega
  have cCast : ((2*k-2:Nat):Int)=2*(k:Int)-2 := by omega
  have dCast : ((n-1-(2*k-2):Nat):Int)=(n:Int)-2*(k:Int)+1 := by omega
  simp only [cap,if_neg first,if_pos second,Nat.cast_add]
  calc
    _ = 2*(triangle (2*k-2):Int)+2*(triangle (n-1-(2*k-2)):Int) := by ring
    _ = _ := by rw [triangle_double_int,triangle_double_int,cCast,dCast];ring

private theorem cap_double_base (k : Nat) (three : 3≤k) :
    2*(cap (2*k-2) (4*k-2-1):Int)=8*(k:Int)*(k:Int)-12*(k:Int)+6 := by
  have first : ¬4*k-2-1≤2*k-2 := by omega
  have second : ¬4*k-2-1≤2*(2*k-2) := by omega
  have remainder : 4*k-2-1-2*(2*k-2)=1 := by omega
  have cCast : ((2*k-2:Nat):Int)=2*(k:Int)-2 := by omega
  simp only [cap,if_neg first,if_neg second,remainder,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have one : triangle 1=1 := rfl
  rw [one]
  calc
    _ = 2*(2*(triangle (2*k-2):Int))+2 := by norm_num;ring
    _ = _ := by rw [triangle_double_int,cCast];ring

private theorem endpoint_cap (k n : Nat) (three : 3≤k) (large : 2*k≤n)
    (upper : n≤4*k-2) :
    max (value n (k+1) (k-1)) (value n (2*k-2) 2)≤cap (2*k-2) (n-1) := by
  have first := (budgetFact% Erdos556External.KopylovBudget.value_double)
    n (k+1) (k-1) (by omega) (by omega)
  have second := (budgetFact% Erdos556External.KopylovBudget.value_double)
    n (2*k-2) 2 (by omega) (by omega)
  have minusOne : ((k-1:Nat):Int)=(k:Int)-1 := by omega
  have minusTwo : ((2*k-2:Nat):Int)=2*(k:Int)-2 := by omega
  simp only [Nat.cast_add,Nat.cast_one] at first
  rw [minusOne] at first
  rw [minusTwo] at second
  by_cases middle : n≤4*k-3
  · have doubled := cap_double_middle k n three large middle
    have consecutive1 := (quarterFact% Erdos556External.ExteriorStrictQuarter.consecutive_product)
      ((n:Int)-3*(k:Int)+2)
    have consecutive2 := (quarterFact% Erdos556External.ExteriorStrictQuarter.consecutive_product)
      ((n:Int)-2*(k:Int)-1)
    have successor1 : ((n:Int)-3*(k:Int)+2)+1=(n:Int)-3*(k:Int)+3 := by omega
    have successor2 : ((n:Int)-2*(k:Int)-1)+1=(n:Int)-2*(k:Int) := by omega
    rw [successor1] at consecutive1
    rw [successor2] at consecutive2
    have gap1 : 2*(cap (2*k-2) (n-1):Int)=2*(value n (k+1) (k-1):Int)+
        ((n:Int)-3*(k:Int)+2)*((n:Int)-3*(k:Int)+3)+2*(k:Int)-4 := by
      rw [doubled,first];ring
    have gap2 : 2*(cap (2*k-2) (n-1):Int)=2*(value n (2*k-2) 2:Int)+
        ((n:Int)-2*(k:Int)-1)*((n:Int)-2*(k:Int))+4*(k:Int)-10 := by
      rw [doubled,second];ring
    exact Nat.max_le.mpr ⟨by omega,by omega⟩
  · have base : n=4*k-2 := by omega
    have nCast : (n:Int)=4*(k:Int)-2 := by omega
    have doubled := cap_double_base k three
    rw [←base] at doubled
    have positive1 : 0≤(k:Int)*((k:Int)-1) := mul_nonneg (by omega) (by omega)
    have positive2 : 0≤2*(k:Int)*(2*(k:Int)-5) := mul_nonneg (by omega) (by omega)
    have gap1 : 2*(cap (2*k-2) (n-1):Int)=2*(value n (k+1) (k-1):Int)+
        (k:Int)*((k:Int)-1) := by rw [doubled,first,nCast];ring
    have gap2 : 2*(cap (2*k-2) (n-1):Int)=2*(value n (2*k-2) 2:Int)+
        2*(k:Int)*(2*(k:Int)-5) := by rw [doubled,second,nCast];ring
    exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem small_order_circumference_bound {n k : Nat} (G : Graph n)
    (three : 3≤k) (small : n≤4*k-2) (avoid : ¬G.HasCycleAtLeast (2*k)) :
    G.edgeCount≤cap (2*k-2) (n-1) := by
  classical
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each (b : VertexSubset n) (member : b∈blocks.blocks) :
      (G.induced b.vertex).edgeCount≤cap (2*k-2) (b.order-1) := by
    by_cases tiny : b.order≤2*k-1
    · have complete := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound)
        (G.induced b.vertex) (List.finRange b.order)
      rw [Graph.edgeCountIn_finRange,List.length_finRange] at complete
      have positive : 1≤b.order := by have bound:=blocks.order_ge_two b member;omega
      have same : cap (2*k-2) (b.order-1)=Nat.choose b.order 2 := by
        rw [cap,if_pos (by omega : b.order-1≤2*k-2)]
        simp only [triangle,Nat.sub_add_cancel positive]
      simpa only [same] using complete
    · have connected : (G.induced b.vertex).IsTwoConnected :=
        (blocks.connected b member).resolve_left (by omega)
      have noLong : ¬(G.induced b.vertex).HasCycleAtLeast (2*k) := by
        rintro ⟨len,lower,vertices,distinct,edges⟩
        exact avoid ⟨len,lower,b.vertex ∘ vertices,b.injective.comp distinct,edges⟩
      have bound := KopylovEven.kopylov_even (G.induced b.vertex) three (by omega) connected noLong
      have first : b.order-k-1=b.order-(k+1) := by omega
      have second : b.order-2*k+2=b.order-(2*k-2) := by omega
      rw [first,second] at bound
      change (G.induced b.vertex).edgeCount≤max (value b.order (k+1) (k-1))
        (value b.order (2*k-2) 2) at bound
      exact Nat.le_trans bound (endpoint_cap k b.order three (by omega)
        (Nat.le_trans b.order_le small))
  have sums : ∀ xs : List (VertexSubset n),
      (∀ b∈xs,(G.induced b.vertex).edgeCount≤cap (2*k-2) (b.order-1)) →
      (xs.map (fun b=>(G.induced b.vertex).edgeCount)).sum≤
        (xs.map (fun b=>cap (2*k-2) (b.order-1))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons b bs ih =>
      intro bounds
      have head:=bounds b (by simp)
      have tail:=ih (fun a ha=>bounds a (List.mem_cons_of_mem b ha))
      simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add head tail
  rw [blocks.edge_sum]
  exact Nat.le_trans (sums blocks.blocks each) (Nat.le_trans
    ((blockFact% Erdos556External.ExteriorBlockReduction.potential_sum) blocks.blocks
      (fun b : VertexSubset n=>b.order-1) (cap (2*k-2)) (n-1) (cap_zero _)
      (fun a b room=>cap_add _ a b (by omega)) blocks.vertex_budget)
    (cap_mono _ _ _ blocks.vertex_budget))

#check small_order_circumference_bound
#print axioms small_order_circumference_bound
end Erdos556External.WoodallEven
