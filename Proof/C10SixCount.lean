module
import all C10SixTrace
namespace Erdos556External.C10SixCount
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C12SixTrace
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

def Off {V : Type u} (G : SimpleGraph V) (v : Nat→V) (p m : Nat) : Prop :=
  ∀ i j,i<(p+8)→j<(p+8)→arc m i j=true→¬G.Adj (v i) (v j)

def Deny {V : Type u} (G : SimpleGraph V) (v : Nat→V) (p m f : Nat) : Prop :=
  Sound G v (p+8) m → Off G v p f → False

theorem branch {V : Type u} {G : SimpleGraph V} {v : Nat→V} {p m f : Nat} (roof : p≤7)
    (a b : Nat) (lo : a<(p+8)) (hi : b<(p+8))
    (yes : Deny G v p (m ||| pair a b) f)
    (no : Deny G v p m (f ||| pair a b)) : Deny G v p m f := by
  intro sound off
  by_cases hit : G.Adj (v a) (v b)
  · exact yes (add sound (by omega) (by omega) (by omega) hit) off
  apply no sound
  intro i j short small edge valid
  unfold arc pair at edge
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_or,Bool.or_eq_true_iff] at edge
  rcases edge with edge|edge|edge
  · exact off _ _ short small edge valid
  · have eq : 18*i+j=18*a+b := by
      simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
      omega
    rw [show i=a by omega,show j=b by omega] at valid
    exact hit valid
  have eq : 18*i+j=18*b+a := by
    simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
    omega
  rw [show i=b by omega,show j=a by omega] at valid
  exact hit valid.symm

def Far {V : Type u} (p : Nat) (v : Nat→V) (x : V) : Prop := ∀ i : Fin (p+8),v i.val≠x

private theorem count {V : Type u} [Fintype V] {p : Nat} (v : Nat→V)
    (inj : ∀ i j,i<(p+8)→j<(p+8)→v i=v j→i=j) :
    Fintype.card {x : V // Far p v x}+(p+8)≤Fintype.card V := by
  classical
  let Z := {x : V // Far p v x}
  let send : Z ⊕ Fin (p+8) → V := Sum.elim Subtype.val (fun i=>v i.val)
  have once : Function.Injective send := by
    intro a b eq
    rcases a with x|i <;> rcases b with y|j
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (x.property j eq.symm).elim
    · exact (y.property i eq).elim
    exact congrArg Sum.inr (Fin.ext (inj _ _ i.isLt j.isLt eq))
  have bound := Fintype.card_le_of_injective send once
  rwa [Fintype.card_sum,Fintype.card_fin] at bound

def Cell (p k : Nat) := Fin k × Fin (p+8)

theorem total {V : Type u} [Fintype V] {p k δ cap : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (v : Nat→V)
    (inj : ∀ i j,i<(p+8)→j<(p+8)→v i=v j→i=j)
    (r : Fin k→Fin (p+8)) (cost : cap+Fintype.card V<k*δ+(p+8))
    (label : Fin k→Fin (p+8)→Nat)
    (range : ∀ (i : Fin k) (j : Fin (p+8)),G.Adj (v (r i).val) (v j.val)→label i j < cap)
    (unique : ∀ (i : Fin k) (j : Fin (p+8)) (a : Fin k) (b : Fin (p+8)),G.Adj (v (r i).val) (v j.val)→G.Adj (v (r a).val) (v b.val)→
      label i j=label a b→i=a ∧ j=b)
    (outside : ∀ i j,i<j → ∀ x,Far p v x→G.Adj (v (r i).val) x→¬G.Adj (v (r j).val) x) : False := by
  classical
  let Z := {x : V // Far p v x}
  let D := Σ i : Fin k,{x : V // G.Adj (v (r i).val) x}
  have select (d : D) : ∃ z : Fin cap ⊕ Z,
      (∃ j : Fin (p+8),∃ a : Fin cap,z=Sum.inl a ∧ v j.val=d.2.val ∧ a.val=label d.1 j) ∨
      (∃ x : Z,z=Sum.inr x ∧ x.val=d.2.val) := by
    by_cases far : Far p v d.2.val
    · exact ⟨Sum.inr ⟨d.2.val,far⟩,Or.inr ⟨_,rfl,rfl⟩⟩
    unfold Far at far
    push Not at far
    obtain ⟨j,eq⟩ := far
    have valid := d.2.property
    rw [←eq] at valid
    let a : Fin cap := ⟨label d.1 j,range _ _ valid⟩
    exact ⟨Sum.inl a,Or.inl ⟨j,a,rfl,eq,rfl⟩⟩
  choose send good using select
  have once : Function.Injective send := by
    rintro ⟨i,x,hx⟩ ⟨a,y,hy⟩ eq
    obtain (⟨j,t,e,h,lab⟩|⟨z,e,h⟩) := good ⟨i,x,hx⟩ <;>
      obtain (⟨b,u,f,l,val⟩|⟨w,f,l⟩) := good ⟨a,y,hy⟩ <;> rw [e,f] at eq
    · change v j.val=x at h
      change v b.val=y at l
      subst x y
      have same : t=u := Sum.inl.inj eq
      have labels : label i j=label a b := lab.symm.trans ((congrArg Fin.val same).trans val)
      obtain ⟨rfl,rfl⟩ := unique i j a b hx hy labels
      rfl
    · cases eq
    · cases eq
    have same : z=w := Sum.inr.inj eq
    subst w
    change z.val=x at h
    change z.val=y at l
    subst x y
    have ij : i=a := by
      rcases lt_trichotomy i a with lt|e|gt
      · exact (outside i a lt z.val z.property hx hy).elim
      · exact e
      exact (outside a i gt z.val z.property hy hx).elim
    subst a
    rfl
  have bound := Fintype.card_le_of_injective send once
  rw [Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin] at bound
  change (∑ i : Fin k,degree G.Adj (v (r i).val))≤cap+Fintype.card Z at bound
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>minimum (v (r i).val))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
  have order := count (p:=p) v inj
  change Fintype.card Z+(p+8)≤Fintype.card V at order
  omega

#print axioms total
end Erdos556External.C10SixCount
