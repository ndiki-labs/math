module
public meta import Lean.PrivateName
import all C8OrderTwentyFour

/-! Christian Hissibini, private. The Erdős–Gallai path edge budget,
in the actual labelled graph used by the exterior reductions. -/
namespace Erdos556External.C8ExteriorPathBudget
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "pathBudgetBrandt%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine h.getId))

theorem bound (d : Nat) (positive : 1≤d) :
    ∀ n,∀ G : Graph n,(∀ a b,¬Nonempty (G.SimplePath d a b)) → 2*G.edgeCount≤(d-1)*n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    intro G avoids
    classical
    have subBound (xs : List (Fin n)) (nd : xs.Nodup) (less : xs.length<n) :
        2*G.edgeCountIn xs≤(d-1)*xs.length := by
      let f (j : Fin xs.length) : Fin n := xs[j.val]
      let H := G.induced f
      have inj : Function.Injective f := fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
      have rows : (List.finRange xs.length).map f=xs := by
        apply List.ext_getElem
        · simp
        intro a h₁ h₂
        simp only [List.getElem_map,List.getElem_finRange,f,Fin.val_cast]
      have identified : H.edgeCount=G.edgeCountIn xs := by
        rw [←H.edgeCountIn_finRange,Graph.edgeCountIn_induced,rows]
      have cap := smaller xs.length less H (by
        rintro a b ⟨P⟩
        exact avoids (f a) (f b) ⟨P.liftInduced f inj⟩)
      rwa [identified] at cap
    by_cases small : n=0
    · subst n
      rw [←G.edgeCountIn_finRange]
      simp [Graph.edgeCountIn]
    obtain ⟨p,a,b,P,longest,left,right⟩ :=
      (pathBudgetBrandt% RamseyC9.Graph.longest_path_with_endpoint_degrees) G (by omega)
    have shorter : p<d := by
      by_contra overflow
      let i : Fin (p+1) := 0
      let j : Fin (p+1) := ⟨d,by omega⟩
      have segment : G.SimplePath d (P.vertex i) (P.vertex j) := P.segment i j (by
        change 0≤d
        omega)
      exact avoids _ _ ⟨segment⟩
    by_cases close : p<G.degreeIn P.vertexList a+G.degreeIn P.vertexList b
    · obtain ⟨rim,once,edges,_⟩ := G.cycle_embedding_of_path_endpoint_degree_sum_gt P close
      obtain ⟨out,distinct,fresh,_,perm,order⟩ := Graph.partition_around rim once
      let band := (List.finRange (p+1)).map rim
      have coverLen : band.length=p+1 := by simp [band]
      have nonCross (x : Fin n) (ext : x∈out) (i : Fin (p+1)) : ¬G.Adj x (rim i) := by
        intro path
        have across : cycleStep (cycleStep i 1) p=i := by
          rw [cycleStep_add,Nat.add_comm 1 p,cycleStep_period]
        let around := (G.path_along_cycle rim once edges (cycleStep i 1) (l:=p) (by omega)).reframe
          rfl (congrArg rim across)
        let longer := around.snoc x (fun j e=>fresh x ext _ e.symm) (G.symmetric path)
        have bad := longest (p+1) _ _ ⟨longer⟩
        omega
      have noCross (x : Fin n) (ext : x∈out) : G.degreeIn band x=0 := by
        unfold Graph.degreeIn
        apply List.countP_eq_zero.mpr
        intro v hv
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
        simp [nonCross x ext i]
      have crossPaid := CutEdgeBudget.row_sum_le out (G.degreeIn band) 0 (fun x mem=>(noCross x mem).le)
      simp only [Nat.mul_zero] at crossPaid
      have inside (v : Fin n) (mem : v∈band) : G.degreeIn band v≤d-1 := by
        have cap := G.degreeIn_le_pred_length mem
        rw [coverLen] at cap
        omega
      have insideSum := CutEdgeBudget.row_sum_le band (G.degreeIn band) (d-1) inside
      rw [coverLen,Nat.mul_comm] at insideSum
      have insideEq := G.degree_sum band
      have outside := subBound out distinct (by omega)
      have main := G.edgeCountIn_perm perm
      rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append] at main
      change G.edgeCount=G.edgeCountIn out+G.edgeCountIn band+(out.map (G.degreeIn band)).sum at main
      have paid := Nat.add_le_add outside (show 2*G.edgeCountIn band≤(d-1)*(p+1) by omega)
      rw [←Nat.mul_add (d-1) out.length (p+1),show out.length+(p+1)=n by omega] at paid
      omega
    have few : 2*G.degreeIn (List.finRange n) a≤d-1 ∨
        2*G.degreeIn (List.finRange n) b≤d-1 := by omega
    obtain ⟨v,low⟩ : ∃ v,2*G.degreeIn (List.finRange n) v≤d-1 :=
      few.elim (fun h=>⟨a,h⟩) (fun h=>⟨b,h⟩)
    let rest := (List.finRange n).erase v
    have size : rest.length=n-1 := by simp [rest]
    have restCap := subBound rest ((List.nodup_finRange n).erase _) (by omega)
    have remove := G.edgeCountIn_erase (List.mem_finRange v)
    change G.edgeCountIn (List.finRange n)=G.edgeCountIn rest+G.degreeIn (List.finRange n) v at remove
    rw [Graph.edgeCountIn_finRange] at remove
    have paid := Nat.add_le_add restCap low
    rw [←Nat.mul_succ,show rest.length.succ=n by omega] at paid
    omega

theorem actual {n d : Nat} (G : Graph n) (xs : List (Fin n)) (nd : xs.Nodup) (positive : 1≤d)
    (avoid : ∀ a b (P : G.SimplePath d a b),(∀ i,P.vertex i∈xs) → False) :
    2*G.edgeCountIn xs≤(d-1)*xs.length := by
  let f (i : Fin xs.length) : Fin n := xs[i.val]
  let H := G.induced f
  have inj : Function.Injective f := fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
  have indexed : (List.finRange xs.length).map f=xs := by
    apply List.ext_getElem
    · simp
    intro a h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,f,Fin.val_cast]
  have count : H.edgeCount=G.edgeCountIn xs := by
    rw [←H.edgeCountIn_finRange,Graph.edgeCountIn_induced,indexed]
  have sides : ∀ a b,¬Nonempty (H.SimplePath d a b) := by
    rintro a b ⟨P⟩
    exact avoid _ _ (P.liftInduced f inj) (fun j=>List.getElem_mem (l:=xs) (P.vertex j).isLt)
  simpa only [count] using bound d positive xs.length H sides

#print axioms bound
#print axioms actual
end Erdos556External.C8ExteriorPathBudget
