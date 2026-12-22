module
import all C14SevenBook
import all C14SevenContacts

/-! A seven-edge detour over a gap of six can be shortened when the residual
order is less than three times the minimum degree plus nine. -/
namespace Erdos556External.C14Seven
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

private theorem flags : ∀ a b c : Bool, ∃ f : Fin 8,
    f.val.testBit 0=a ∧ f.val.testBit 1=b ∧ f.val.testBit 2=c := by decide +kernel

private theorem pairs : ∀ (f : Fin 8) (x y : Fin 6),x.val<y.val→x.val%2=y.val%2→
    ((row f x).val+3≤(row f y).val ∧ (row f y).val≤(row f x).val+6) ∨
    (row f x=0 ∧ row f y=2 ∧ f.val.testBit 2=true) := by decide +kernel

theorem shorten {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (size : Fintype.card V<3*δ+9)
    (P : Path G.Adj (11+1)) (Q : Path G.Adj (7+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (i j : Fin 12) (gap : i.val+6=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 7)) (P.vertex j)) :
    ∃ r,3≤r ∧ r≤6 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 7) ∧
      ∀ i j,P.vertex i≠R.vertex j := by
  classical
  by_contra missing
  have jump (i j : Fin 8) (lo : i.val+2≤j.val) (hi : j.val ≤ i.val+5)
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
  obtain ⟨f,f06,f07,f17⟩ := flags (decide (G.Adj (Q.vertex 0) (Q.vertex 6)))
    (decide (G.Adj (Q.vertex 0) (Q.vertex 7))) (decide (G.Adj (Q.vertex 1) (Q.vertex 7)))
  have toEdge (a b : Fin 8) (ok : step f a b) : G.Adj (Q.vertex a) (Q.vertex b) := by
    rcases ok with next|⟨yes,rfl,rfl⟩|⟨yes,rfl,rfl⟩|⟨yes,rfl,rfl⟩
    · let k : Fin 7 := ⟨a.val,by omega⟩
      rw [show a=k.castSucc from Fin.ext rfl,show b=k.succ from Fin.ext next.symm]
      exact Q.step k
    · exact of_decide_eq_true (f06.symm.trans yes)
    · exact of_decide_eq_true (f07.symm.trans yes)
    exact of_decide_eq_true (f17.symm.trans yes)
  have edges (a b : Fin 8) (ok : adjacent f a b) : G.Adj (Q.vertex a) (Q.vertex b) :=
    ok.elim (toEdge _ _) (fun h=>(toEdge _ _ h).symm)
  have known (a b : Fin 8) (lt : a.val<b.val) (e : G.Adj (Q.vertex a) (Q.vertex b)) :
      step f a b := by
    by_cases near : a.val+1=b.val
    · exact Or.inl near
    have far : a.val+6≤b.val := by
      by_contra bad
      exact jump a b (by omega) (by omega) e
    have cases : (a=0 ∧ b=6) ∨ (a=0 ∧ b=7) ∨ (a=1 ∧ b=7) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inl ⟨f06.trans (decide_eq_true e),rfl,rfl⟩)
    · exact .inr (.inr (.inl ⟨f07.trans (decide_eq_true e),rfl,rfl⟩))
    exact .inr (.inr (.inr ⟨f17.trans (decide_eq_true e),rfl,rfl⟩))
  have internal (a b : Fin 8) (e : G.Adj (Q.vertex a) (Q.vertex b)) : adjacent f a b := by
    have ne : a.val≠b.val := fun eq=>G.ne_of_adj e (congrArg Q.vertex (Fin.ext eq))
    by_cases before : a.val<b.val
    · exact Or.inl (known a b before e)
    exact Or.inr (known b a (by omega) e.symm)
  have capQ (a : Fin 6) :
      contacts Q (Q.vertex (row f a))≤Fintype.card {b : Fin 8 // adjacent f (row f a) b} := by
    let embed (b : {b : Fin 8 // G.Adj (Q.vertex (row f a)) (Q.vertex b)}) :
        {b : Fin 8 // adjacent f (row f a) b} := ⟨b.val,internal _ _ b.property⟩
    exact Fintype.card_le_of_injective embed (fun _ _ eq=>Subtype.ext
      (congrArg (fun u : {b : Fin 8 // adjacent f (row f a) b}=>u.val) eq))
  have sumQ : (∑ a : Fin 6,contacts Q (Q.vertex (row f a))) ≤ inside f :=
    Finset.sum_le_sum (fun a _=>capQ a)
  let Z := Exterior P Q apart
  let touch (a : Fin 8) (z : Z) := G.Adj (Q.vertex a) z.val.val
  let sees (a : Fin 6) (z : Z) := touch (row f a) z
  have incompatible (x y : Fin 6) (z : Z) (lt : x.val<y.val) (same : x.val%2=y.val%2)
      (left : sees x z) (right : sees y z) : False := by
    have off : ∀ t,Q.vertex t≠z.val.val := fun t e=>z.property t (Subtype.ext e)
    rcases pairs f x y lt same with ⟨lo,hi⟩|⟨one,two,chord⟩
    · obtain ⟨r,_,lower,short,R,first,last,support⟩ :=
        PathSegmentSplice.fresh_shortcut Q (row f x) (row f y) (by omega) (by omega)
          z.val.val off left right.symm
      refine missing ⟨r,lower,by omega,R,first,last,?_⟩
      intro a b
      rcases support b with ⟨t,eq⟩|eq
      · rw [eq];exact apart _ _
      rw [eq];exact z.val.property _
    unfold sees at left right
    rw [one] at left
    rw [two] at right
    have edge : G.Adj (Q.vertex 1) (Q.vertex 7) := of_decide_eq_true (f17.symm.trans chord)
    have back : G.Adj (Q.vertex 2) (Q.vertex 1) := (Q.step 1).symm
    let R : Path G.Adj (4+1) := Erdos556.IndexedPaths.ofList
      [Q.vertex 0,z.val.val,Q.vertex 2,Q.vertex 1,Q.vertex 7]
      ⟨by simp [Q.injective.eq_iff,off,Ne.symm (off 1),Ne.symm (off 2),Ne.symm (off 7)] <;> decide,
        .cons left (.cons right.symm (.cons back (.cons edge (.single _))))⟩ rfl
    refine missing ⟨4,by decide,by decide,R,rfl,rfl,?_⟩
    intro a b
    fin_cases b
    · exact apart a 0
    · exact z.val.property a
    · exact apart a 2
    · exact apart a 1
    exact apart a 7
  have capZ (z : Z) : Fintype.card {a : Fin 6 // sees a z}≤2 := by
    let color (a : {a : Fin 6 // sees a z}) : Fin 2 := ⟨a.val.val%2,Nat.mod_lt _ (by decide)⟩
    have once : Function.Injective color := by
      intro a b same
      have eq : a.val.val%2=b.val.val%2 := congrArg Fin.val same
      by_cases first : a.val.val<b.val.val
      · exact (incompatible a.val b.val z first eq a.property b.property).elim
      by_cases last : b.val.val<a.val.val
      · exact (incompatible b.val a.val z last eq.symm b.property a.property).elim
      exact Subtype.ext (Fin.ext (by omega))
    exact (Fintype.card_le_of_injective color once).trans_eq (Fintype.card_fin _)
  let A := Σ a : Fin 6,{z : Z // sees a z}
  let B := Σ z : Z,{a : Fin 6 // sees a z}
  let swap : A ≃ B :=
    ⟨fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,
      fun _=>rfl,fun _=>rfl⟩
  have count := Fintype.card_congr swap
  dsimp only [A,B] at count
  rw [Fintype.card_sigma,Fintype.card_sigma] at count
  have sumZ := Finset.sum_le_sum (s:=(Finset.univ : Finset Z)) (fun z _=>capZ z)
  rw [←count,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sumZ
  have sumP := contact_bound G P Q apart absent i j gap enter leave f edges (checked f)
  have each (a : Fin 6) : δ≤contacts P (Q.vertex (row f a))+contacts Q (Q.vertex (row f a))+
      Fintype.card {z : Z // sees a z} := by
    let v : Outside P := ⟨Q.vertex (row f a),fun i=>apart i _⟩
    have d := minimum v.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart v,exterior_rows G P Q apart (fun _=>v) 0] at d
    exact d
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6))) (fun a _=>each a)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  have order := split_order G P Q apart
  change Fintype.card V=20+Fintype.card Z at order
  omega

#print axioms shorten
end Erdos556External.C14Seven
