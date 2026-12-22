module
import all Erdos556.Statement
import all Erdos556.DenseCorePaths
import all Erdos556.FiniteReserves

/-! Private #556, Christian Hissibini.
Derive the actual one-pivot / two-pivot mark pools from degrees on the full
real cut and the budget of removed anchors. The proof does not transfer a
codegree to an arbitrary restricted witness view.
-/
namespace Erdos556.CommonNeighbourPools

def neighbours {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u : Fin N) : List (Fin N) :=
  vertices.filter (fun x => decide (colour u x=c))

def common {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) : List (Fin N) :=
  vertices.filter (fun x => decide (colour u x=c) && decide (colour v x=c))

theorem mem_common {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v x : Fin N) :
    x ∈ common vertices colour c u v ↔ x ∈ vertices ∧ colour u x=c ∧ colour v x=c := by
  simp [common, Bool.and_eq_true]

theorem common_transition {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (symmetric : ∀ x y, colour x y=colour y x) (c : Fin 3) (u v x : Fin N)
    (member : x ∈ common vertices colour c u v) : colour u x=c ∧ colour x v=c := by
  have h := (mem_common vertices colour c u v x).mp member
  exact ⟨h.2.1, (symmetric x v).trans h.2.2⟩

theorem common_distinct {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) (distinct : vertices.Nodup) :
    (common vertices colour c u v).Nodup := distinct.filter _

theorem degree_intersection {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) :
    (neighbours vertices colour c u).length+(neighbours vertices colour c v).length ≤
      vertices.length+(common vertices colour c u v).length := by
  exact DenseCorePaths.common_count vertices (fun x => decide (colour u x=c))
    (fun x => decide (colour v x=c))

theorem one_pivot_codegree {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) (rho m : Nat)
    (pivot : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*(rho*m))
    (ordinary : vertices.length ≤ 2*(neighbours vertices colour c v).length) :
    rho*m/1000+1 ≤ (common vertices colour c u v).length := by
  have count := degree_intersection vertices colour c u v
  omega

theorem two_pivot_codegree {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) (rho m : Nat)
    (pivotU : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*(rho*m))
    (pivotV : 2000*(neighbours vertices colour c v).length > 1000*vertices.length+2*(rho*m)) :
    2*(rho*m)/1000+1 ≤ (common vertices colour c u v).length := by
  have count := degree_intersection vertices colour c u v
  omega

noncomputable def freePool (vertices banned : List V) (side : V → Bool) : List V :=
  (DistinctRepresentatives.available vertices banned).filter side

theorem mem_freePool (vertices banned : List V) (side : V → Bool) (x : V) :
    x ∈ freePool vertices banned side ↔ x ∈ vertices ∧ x ∉ banned ∧ side x=true := by
  simp [freePool, DistinctRepresentatives.mem_available, and_assoc]

theorem freePool_distinct (vertices banned : List V) (side : V → Bool)
    (distinct : vertices.Nodup) : (freePool vertices banned side).Nodup := by
  classical
  exact (distinct.filter _).filter _

theorem cut_budget (vertices banned : List V) (left right : V → Bool)
    (distinct : vertices.Nodup) (cover : ∀ x ∈ vertices, (left x || right x)=true) :
    vertices.length ≤ (freePool vertices banned left).length+
      (freePool vertices banned right).length+banned.length := by
  let available := DistinctRepresentatives.available vertices banned
  have all : available.filter (fun x => left x || right x)=available := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact cover x ((DistinctRepresentatives.mem_available x vertices banned).mp hx).1
  have sides := FiniteReserves.filter_or_bound available left right
  rw [all] at sides
  have removed := DistinctRepresentatives.available_budget vertices banned distinct
  change vertices.length ≤ available.length+banned.length at removed
  change vertices.length ≤ (available.filter left).length+(available.filter right).length+banned.length
  omega

theorem marked_pool_bound (vertices banned : List V) (left right : V → Bool)
    (distinct : vertices.Nodup) (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (lower budget quota : Nat) (many : lower ≤ vertices.length)
    (removed : banned.length ≤ budget) (fewOther : (freePool vertices banned right).length < quota) :
    lower-budget-(quota-1) ≤ (freePool vertices banned left).length := by
  have count := cut_budget vertices banned left right distinct cover
  omega

theorem one_pivot_marks {N : Nat} (vertices banned : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) (rho m budget : Nat) (left right : Fin N → Bool)
    (distinct : vertices.Nodup) (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (pivot : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*(rho*m))
    (ordinary : vertices.length ≤ 2*(neighbours vertices colour c v).length)
    (removed : banned.length ≤ budget)
    (fewOther : (freePool (common vertices colour c u v) banned right).length < 2) :
    rho*m/1000-budget ≤ (freePool (common vertices colour c u v) banned left).length := by
  have marked := marked_pool_bound (common vertices colour c u v) banned left right
    (common_distinct vertices colour c u v distinct)
    (fun x hx => cover x ((mem_common vertices colour c u v x).mp hx).1)
    (rho*m/1000+1) budget 2 (one_pivot_codegree vertices colour c u v rho m pivot ordinary)
    removed fewOther
  omega

theorem two_pivot_marks {N : Nat} (vertices banned : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) (rho m budget : Nat) (left right : Fin N → Bool)
    (distinct : vertices.Nodup) (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (pivotU : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*(rho*m))
    (pivotV : 2000*(neighbours vertices colour c v).length > 1000*vertices.length+2*(rho*m))
    (removed : banned.length ≤ budget)
    (fewOther : (freePool (common vertices colour c u v) banned right).length < 3) :
    2*(rho*m)/1000-(budget+1) ≤ (freePool (common vertices colour c u v) banned left).length := by
  have marked := marked_pool_bound (common vertices colour c u v) banned left right
    (common_distinct vertices colour c u v distinct)
    (fun x hx => cover x ((mem_common vertices colour c u v x).mp hx).1)
    (2*(rho*m)/1000+1) budget 3 (two_pivot_codegree vertices colour c u v rho m pivotU pivotV)
    removed fewOther
  omega

end Erdos556.CommonNeighbourPools
