module
import all C12EightBookCheck

namespace Erdos556External.C12Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

def Reduced {V : Type u} {p : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) : Prop :=
  ∃ r,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
    R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 8) ∧
    ∀ i j,P.vertex i≠R.vertex j

theorem fence {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (missing : ¬Reduced P Q) (z : V) (offP : ∀ a,P.vertex a≠z) (offQ : ∀ b,Q.vertex b≠z)
    (a b : Fin 9) (left : G.Adj (Q.vertex a) z) (right : G.Adj (Q.vertex b) z)
    (lo : a.val+3≤b.val) (hi : b.val≤a.val+7) : False := by
  obtain ⟨r,_,lower,short,R,first,last,support⟩ :=
    PathSegmentSplice.fresh_shortcut Q a b lo (by omega) z offQ left right.symm
  refine missing ⟨r,lower,by omega,R,first,last,?_⟩
  intro x y
  rcases support y with ⟨t,eq⟩|eq
  · rw [eq];exact apart _ _
  rw [eq];exact offP _

theorem reserve {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (missing : ¬Reduced P Q) (z : V) (offP : ∀ a,P.vertex a≠z) (offQ : ∀ b,Q.vertex b≠z)
    (b : Fin 9) (middle : 1≤b.val ∧ b.val≤7)
    (hit : G.Adj (Q.vertex b) z)
    (wing : (G.Adj (Q.vertex 0) (Q.vertex 7) ∧ G.Adj (Q.vertex 8) z) ∨
      (G.Adj (Q.vertex 1) (Q.vertex 8) ∧ G.Adj (Q.vertex 0) z)) : False := by
  rcases wing with ⟨link,endHit⟩|⟨link,startHit⟩
  · have d : 6≤b.val := by
      by_contra bad
      exact fence G P Q apart missing z offP offQ b 8 hit endHit (by omega) (by omega)
    have cases : b=6 ∨ b=7 := by omega
    rcases cases with rfl|rfl
    · have back : G.Adj (Q.vertex 7) (Q.vertex 6) := (Q.step 6).symm
      let R : Path G.Adj (4+1) := Erdos556.IndexedPaths.ofList
        [Q.vertex 0,Q.vertex 7,Q.vertex 6,z,Q.vertex 8]
        ⟨by simp [Q.injective.eq_iff,offQ,Ne.symm (offQ 8)],
          .cons link (.cons back (.cons hit (.cons endHit.symm (.single _))))⟩ rfl
      refine missing ⟨4,by decide,by decide,R,rfl,rfl,?_⟩
      intro x y
      fin_cases y
      · exact apart x 0
      · exact apart x 7
      · exact apart x 6
      · exact offP x
      exact apart x 8
    let R : Path G.Adj (3+1) := Erdos556.IndexedPaths.ofList
      [Q.vertex 0,Q.vertex 7,z,Q.vertex 8]
      ⟨by simp [Q.injective.eq_iff,offQ,Ne.symm (offQ 8)],
        .cons link (.cons hit (.cons endHit.symm (.single _)))⟩ rfl
    refine missing ⟨3,by decide,by decide,R,rfl,rfl,?_⟩
    intro x y
    fin_cases y
    · exact apart x 0
    · exact apart x 7
    · exact offP x
    exact apart x 8
  have d : b.val≤2 := by
    by_contra bad
    exact fence G P Q apart missing z offP offQ 0 b startHit hit (by omega) (by omega)
  have cases : b=1 ∨ b=2 := by omega
  rcases cases with rfl|rfl
  · let R : Path G.Adj (3+1) := Erdos556.IndexedPaths.ofList
      [Q.vertex 0,z,Q.vertex 1,Q.vertex 8]
      ⟨by simp [Q.injective.eq_iff,offQ,Ne.symm (offQ 1),Ne.symm (offQ 8)],
        .cons startHit (.cons hit.symm (.cons link (.single _)))⟩ rfl
    refine missing ⟨3,by decide,by decide,R,rfl,rfl,?_⟩
    intro x y
    fin_cases y
    · exact apart x 0
    · exact offP x
    · exact apart x 1
    exact apart x 8
  have back : G.Adj (Q.vertex 2) (Q.vertex 1) := (Q.step 1).symm
  let R : Path G.Adj (4+1) := Erdos556.IndexedPaths.ofList
    [Q.vertex 0,z,Q.vertex 2,Q.vertex 1,Q.vertex 8]
    ⟨by simp [Q.injective.eq_iff,offQ,Ne.symm (offQ 2),Ne.symm (offQ 1),Ne.symm (offQ 8)],
      .cons startHit (.cons hit.symm (.cons back (.cons link (.single _))))⟩ rfl
  refine missing ⟨4,by decide,by decide,R,rfl,rfl,?_⟩
  intro x y
  fin_cases y
  · exact apart x 0
  · exact offP x
  · exact apart x 2
  · exact apart x 1
  exact apart x 8

theorem outside {V : Type u} {p mode n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (missing : ¬Reduced P Q) (z : V) (offP : ∀ a,P.vertex a≠z) (offQ : ∀ b,Q.vertex b≠z)
    (W : Fin n→V)
    (base : ∀ a : Fin n,∀ h : a.val<9,W a=Q.vertex ⟨a.val,h⟩)
    (wing : (n=9 ∧ mode=0) ∨ (n=10 ∧ ((mode=1 ∧ G.Adj (Q.vertex 0) (Q.vertex 7)) ∨
      (mode=2 ∧ G.Adj (Q.vertex 1) (Q.vertex 8)))))
    (extra : ∀ a : Fin n,a.val=9→W a=if mode=1 then Q.vertex 8 else Q.vertex 0) :
    Fintype.card {a : Fin n // G.Adj (W a) z}≤3 := by
  classical
  let A := {a : Fin n // G.Adj (W a) z}
  have small : n≤10 := by rcases wing with h|h <;> omega
  by_cases seen : ∃ x : A,x.val.val=9
  · obtain ⟨x,hx⟩ := seen
    have xHit := x.property
    rw [extra x.val hx] at xHit
    have limit (y : A) : y.val.val=0 ∨ y.val.val=8 ∨ y.val.val=9 := by
      by_contra wrong
      have lt : y.val.val<9 := by omega
      have hit := y.property
      rw [base y.val lt] at hit
      refine reserve G P Q apart missing z offP offQ ⟨y.val.val,lt⟩ (by dsimp;omega) hit ?_
      rcases wing with h|⟨_,⟨m,e⟩|⟨m,e⟩⟩
      · omega
      · rw [ite_eq_left m] at xHit
        exact .inl ⟨e,xHit⟩
      rw [ite_eq_right (by omega : mode≠1)] at xHit
      exact .inr ⟨e,xHit⟩
    let tint (a : A) : Fin 3 := ⟨a.val.val-7,by omega⟩
    have inj : Function.Injective tint := by
      intro a b e
      have same : a.val.val-7=b.val.val-7 := congrArg Fin.val e
      have la := limit a
      have lb := limit b
      exact Subtype.ext (Fin.ext (by omega))
    exact (Fintype.card_le_of_injective tint inj).trans_eq (Fintype.card_fin _)
  have lt (a : A) : a.val.val<9 := by
    have ne : a.val.val≠9 := fun e=>seen ⟨a,e⟩
    omega
  let tint (a : A) : Fin 3 := ⟨a.val.val%3,Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective tint := by
    intro a b e
    have same : a.val.val%3=b.val.val%3 := congrArg Fin.val e
    have la := lt a
    have lb := lt b
    have ha := a.property
    have hb := b.property
    rw [base a.val la] at ha
    rw [base b.val lb] at hb
    by_cases earlier : a.val.val<b.val.val
    · exact (fence G P Q apart missing z offP offQ ⟨a.val.val,la⟩ ⟨b.val.val,lb⟩
        ha hb (by dsimp;omega) (by dsimp;omega)).elim
    by_cases later : b.val.val<a.val.val
    · exact (fence G P Q apart missing z offP offQ ⟨b.val.val,lb⟩ ⟨a.val.val,la⟩
        hb ha (by dsimp;omega) (by dsimp;omega)).elim
    exact Subtype.ext (Fin.ext (by omega))
  exact (Fintype.card_le_of_injective tint inj).trans_eq (Fintype.card_fin _)

#print axioms outside
end Erdos556External.C12Eight
