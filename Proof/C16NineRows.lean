module
import all C18ShortenBook
import all CroppedUnorderedGapBudget
import all ShortExteriorSplice

namespace Erdos556External.C16NineRows
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

private def near (i j : Fin 9) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨ i.val+7≤j.val ∨ j.val+7 ≤ i.val

private instance (i j : Fin 9) : Decidable (near i j) := by unfold near;infer_instance

private theorem budget : (∑ i : Fin 9,Fintype.card {j : Fin 9 // near i j})=22 := by decide +kernel

theorem shorten {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (size : Fintype.card V<3*δ+9)
    (P : Path G.Adj (13+1)) (Q : Path G.Adj (8+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) :
    ∃ r,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 8) ∧
      ∀ i j,P.vertex i≠R.vertex j := by
  classical
  by_contra missing
  have jump (i j : Fin 9) (lo : i.val+2≤j.val) (hi : j.val ≤ i.val+6)
      (e : G.Adj (Q.vertex i) (Q.vertex j)) : False := by
    let T : Path G.Adj (1+1) := Erdos556.IndexedPaths.ofList [Q.vertex i,Q.vertex j]
      ⟨by simp [G.ne_of_adj e],.cons e (.single _)⟩ rfl
    obtain ⟨R,first,last,uses⟩ := PathSegmentSplice.replace_segment Q T (by decide) i j (by omega)
      rfl rfl (fun x a b _=>by omega)
    have high := j.isLt
    refine missing ⟨_,by omega,by omega,R,first,last,?_⟩
    intro a b
    rcases uses b with ⟨t,eq⟩|⟨t,low,high,_⟩
    · rw [eq]; exact apart _ _
    omega
  have internal (i j : Fin 9) (e : G.Adj (Q.vertex i) (Q.vertex j)) : near i j := by
    have ne : i.val≠j.val := fun eq=>G.ne_of_adj e (congrArg Q.vertex (Fin.ext eq))
    by_contra bad
    unfold near at bad
    by_cases before : i.val<j.val
    · exact jump i j (by omega) (by omega) e
    exact jump j i (by omega) (by omega) e.symm
  have capQ (i : Fin 9) : contacts Q (Q.vertex i)≤Fintype.card {j : Fin 9 // near i j} := by
    let embed (j : {j : Fin 9 // G.Adj (Q.vertex i) (Q.vertex j)}) :
        {j : Fin 9 // near i j} := ⟨j.val,internal _ _ j.property⟩
    exact Fintype.card_le_of_injective embed (fun _ _ eq=>Subtype.ext (congrArg (fun u : {j : Fin 9 // near i j}=>u.val) eq))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 9))) (fun i _=>capQ i)
  rw [budget] at sumQ
  let Z := Exterior P Q apart
  let line (i : Fin 9) (z : Z) := G.Adj (Q.vertex i) z.val.val
  have separated (i j : Fin 9) (z : Z) (lo : i.val+3≤j.val) (hi : j.val ≤ i.val+7)
      (left : line i z) (right : line j z) : False := by
    have off : ∀ t,Q.vertex t≠z.val.val := fun t e=>z.property t (Subtype.ext e)
    obtain ⟨r,_,lower,short,R,first,last,support⟩ :=
      PathSegmentSplice.fresh_shortcut Q i j (by omega) (by omega) z.val.val off left right.symm
    refine missing ⟨r,lower,by omega,R,first,last,?_⟩
    intro a b
    rcases support b with ⟨t,eq⟩|eq
    · rw [eq];exact apart _ _
    rw [eq];exact z.val.property _
  have capZ (z : Z) : Fintype.card {i : Fin 9 // line i z}≤3 := by
    let color (i : {i : Fin 9 // line i z}) : Fin 3 := ⟨i.val.val%3,Nat.mod_lt _ (by decide)⟩
    have once : Function.Injective color := by
      intro i j same
      have eq : i.val.val%3=j.val.val%3 := congrArg Fin.val same
      have left := i.val.isLt
      have right := j.val.isLt
      by_cases first : i.val.val<j.val.val
      · exact (separated i.val j.val z (by omega) (by omega) i.property j.property).elim
      by_cases last : j.val.val < i.val.val
      · exact (separated j.val i.val z (by omega) (by omega) j.property i.property).elim
      exact Subtype.ext (Fin.ext (by omega))
    exact (Fintype.card_le_of_injective color once).trans_eq (Fintype.card_fin _)
  let A := Σ i : Fin 9,{z : Z // line i z}
  let B := Σ z : Z,{i : Fin 9 // line i z}
  let swap : A ≃ B :=
    ⟨fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,
      fun _=>rfl,fun _=>rfl⟩
  have count := Fintype.card_congr swap
  dsimp only [A,B] at count
  rw [Fintype.card_sigma,Fintype.card_sigma] at count
  have sumZ := Finset.sum_le_sum (s:=(Finset.univ : Finset Z)) (fun z _=>capZ z)
  rw [←count,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sumZ
  have sumP := CroppedUnorderedGapBudget.selected_injective G P Q apart absent id (fun _ _ h=>h)
  change (∑ i : Fin 9,contacts P (Q.vertex i))+2≤22 at sumP
  have each (i : Fin 9) : δ≤contacts P (Q.vertex i)+contacts Q (Q.vertex i)+Fintype.card {z : Z // line i z} := by
    let v : Outside P := ⟨Q.vertex i,fun a=>apart a i⟩
    have d := minimum v.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart v,exterior_rows G P Q apart (fun _=>v) 0] at d
    exact d
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 9))) (fun i _=>each i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  have order := split_order G P Q apart
  change Fintype.card V=23+Fintype.card Z at order
  omega

#print axioms shorten
end Erdos556External.C16NineRows
