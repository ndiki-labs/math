module
import all C8OrderTwentyFive

/-! Christian Hissibini, private. A short exact table for the edge
capacity of C8-free graphs by two-connected blocks. -/
namespace Erdos556External.C8ExteriorCapSeventeen
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def potential (s : Nat) : Nat :=
  ([0,1,3,6,10,15,21,22,24,27,31,36,42,49,56,64,72] : List Nat)[s]?.getD 0

def cap (n : Nat) : Nat := potential (n-1)

private theorem mono {a b : Nat} (le : a≤b) (hi : b≤16) : potential a≤potential b := by
  have table : ∀ (a b : Fin 17),a.val≤b.val → potential a.val≤potential b.val := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ le

private theorem add {a b : Nat} (hi : a+b≤16) : potential a+potential b≤potential (a+b) := by
  have table : ∀ (a b : Fin 17),a.val+b.val≤16 →
      potential a.val+potential b.val≤potential (a.val+b.val) := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ hi

private theorem smallPairs {n : Nat} (hi : n≤7) : C8NearCompleteExterior.pairs n≤cap n := by
  have table : ∀ n : Fin 8,C8NearCompleteExterior.pairs n.val≤cap n.val := by decide +kernel
  exact table ⟨n,by omega⟩

private theorem quarterCap {n : Nat} (low : 8≤n) (hi : n≤17) : n*n<4*(cap n+1) := by
  have table : ∀ n : Fin 18,8≤n.val → n.val*n.val<4*(cap n.val+1) := by decide +kernel
  exact table ⟨n,by omega⟩ low

private theorem kopylovCap {n : Nat} (low : 8≤n) (hi : n≤17) :
    max (Nat.choose (4+1) 2+(4-1)*(n-4-1)) (Nat.choose (2*4-2) 2+2*(n-2*4+2))≤cap n := by
  have table : ∀ n : Fin 18,8≤n.val →
      max (Nat.choose (4+1) 2+(4-1)*(n.val-4-1))
        (Nat.choose (2*4-2) 2+2*(n.val-2*4+2))≤cap n.val := by decide +kernel
  exact table ⟨n,by omega⟩ low

theorem graph {n : Nat} (G : Graph n) (hi : n≤17) (avoid : ¬ContainsExact G 8) :
    G.edgeCount≤cap n := by
  apply edge_bound_from_two_connected G avoid potential (by decide) (by decide)
    (fun a b h roof=>mono h (by omega)) (fun a b roof=>add (by omega))
  intro p pLe H linked absent
  by_cases small : p≤7
  · have edge := C8NearCompleteExterior.edge_cap H (List.finRange p)
    rw [Graph.edgeCountIn_finRange,List.length_finRange] at edge
    exact edge.trans (smallPairs small)
  by_contra dense
  have floor := quarterCap (n:=p) (by omega) (by omega)
  have q : p*p<4*H.edgeCount := by
    change ¬H.edgeCount≤cap p at dense
    omega
  have circumference : ¬H.HasCycleAtLeast 8 := fun l=>
    absent (StrictQuarterCycles.strict_quarter_cycle_interpolation H q 8 (by decide) l)
  have cut := KopylovEven.kopylov_even (m:=4) H (by decide) (by omega) linked circumference
  exact dense (cut.trans (kopylovCap (by omega) (by omega)))

theorem actual {n : Nat} (G : Graph n) (xs : List (Fin n)) (nd : xs.Nodup) (small : xs.length≤17)
    (avoid : ¬ContainsExact G 8) : G.edgeCountIn xs≤cap xs.length := by
  let f (i : Fin xs.length) : Fin n := xs[i.val]
  let H := G.induced f
  have once : Function.Injective f := fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
  have listed : (List.finRange xs.length).map f=xs := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,f,Fin.val_cast]
  have out := graph H small (fun h=>avoid (exact_cycle_of_induced G f once h))
  have count : H.edgeCount=G.edgeCountIn xs := by
    rw [←H.edgeCountIn_finRange,Graph.edgeCountIn_induced,listed]
  rwa [count] at out

#print axioms actual
end Erdos556External.C8ExteriorCapSeventeen
