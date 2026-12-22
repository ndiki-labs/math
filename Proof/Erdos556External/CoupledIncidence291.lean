module
import all Erdos556External.LowerBand701

/-! Private R70 necessary shared incidence spine, Christian Hissibini.
Source r85 IMPAIRS-BLOC2-COUPLAGE-DES-ORDRES, low-band and strong-cover
double counts. The anchors are the FULL real cut; no restriction to a
coarse numerical witness view is made. Consumers: CoupledLowCaps291 and
CoupledOrder291, ultimately the colouring-only odd583 branch (still OPEN).
This module alone is not a Ramsey-domain or admission unit.
-/
namespace Erdos556External.CoupledIncidence291
open Erdos556 Erdos556Splices IncidenceCodegrees IncidenceBands
open FiniteReserves BinomialCertificates MinimalPathCover
set_option autoImplicit false
set_option maxRecDepth 16384
universe u v
variable {A : Type u} {V : Type v}

private theorem tangent (t j : Nat) (ht : t ≤ 42) (hj : j ≤ 85) :
    t*j ≤ chooseCount j 2 + chooseCount (t+1) 2 := by
  have checked : ∀ a : Fin 43, ∀ b : Fin 86,
      a.val*b.val ≤ chooseCount b.val 2 + chooseCount (a.val+1) 2 := by decide
  exact checked ⟨t,by omega⟩ ⟨j,by omega⟩

private theorem tangent_constant (t : Nat) (ht : t ≤ 42) :
    2*chooseCount (t+1) 2 = t*(t+1) := by
  have checked : ∀ a : Fin 43, 2*chooseCount (a.val+1) 2=a.val*(a.val+1) := by decide
  exact checked ⟨t,by omega⟩

theorem band_sum (anchors : List A) (adj : V → A → Bool)
    (ws : List V) (m rho : Nat)
    (band : ∀ w ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj w+2*rho*m) :
    1000*ws.length*anchors.length ≤
      2000*(ws.map (degree anchors adj)).sum+2*rho*ws.length*m := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have head := band w (by simp)
    have tail := ih (fun x hx => band x (List.mem_cons_of_mem w hx))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.add_mul,Nat.mul_add]
    omega

theorem strong_pair (anchors : List A) (adj : V → A → Bool)
    (ws : List V) (m rho r t : Nat)
    (distinct : ws.Nodup) (size : ws.length=r)
    (rBound : r ≤ 85) (tBound : t ≤ 42) (room : t+1 ≤ r)
    (band : ∀ w ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj w+2*rho*m)
    (margin : 1000*chooseCount r 2*m+rho*t*r*m <
      500*t*(r-t-1)*anchors.length) :
    ∃ x ∈ ws, ∃ y ∈ ws, x≠y ∧ m+1 ≤ codegree anchors adj x y := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ x ∈ ws, ∀ y ∈ ws, x≠y → codegree anchors adj x y ≤ m := by
    intro x hx y hy different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨x,hx,y,hy,different,by omega⟩
  have upper := common_sum_upper anchors adj ws distinct m small
  have total := band_sum anchors adj ws m rho band
  have lower := aggregate_from_linear anchors adj ws t (chooseCount (t+1) 2)
    (fun j hj => tangent t j tBound (by omega))
  rw [← row_sum_swap] at lower
  rw [size] at upper total
  have combined : t*(ws.map (degree anchors adj)).sum ≤
      chooseCount r 2*m+chooseCount (t+1) 2*anchors.length := le_trans lower
        (Nat.add_le_add_right upper _)
  have scaledBand := Nat.mul_le_mul_left t total
  have scaledCount := Nat.mul_le_mul_left 2000 combined
  have countIdentity : 2000*chooseCount (t+1) 2*anchors.length =
      1000*t*(t+1)*anchors.length := by
    calc
      _ = 1000*(2*chooseCount (t+1) 2)*anchors.length := by ring
      _ = _ := by rw [tangent_constant t tBound]; ring
  have rSum : r=(t+1)+(r-t-1) := by omega
  have cancel : 1000*t*r*anchors.length =
      1000*t*(t+1)*anchors.length+1000*t*(r-t-1)*anchors.length := by
    conv_lhs => rw [rSum]
    ring
  have scaledTotal : 1000*t*r*anchors.length ≤
      2000*(t*(ws.map (degree anchors adj)).sum)+2*rho*t*r*m := by
    convert scaledBand using 1 <;> ring
  have scaledUpper : 2000*(t*(ws.map (degree anchors adj)).sum) ≤
      2000*chooseCount r 2*m+1000*t*(t+1)*anchors.length := by
    calc
      _ ≤ 2000*(chooseCount r 2*m+chooseCount (t+1) 2*anchors.length) := scaledCount
      _ = _ := by rw [Nat.mul_add]; rw [show 2000*(chooseCount (t+1) 2*anchors.length)=
        2000*chooseCount (t+1) 2*anchors.length by ring,countIdentity]; ring
  have doubledMargin : 2000*chooseCount r 2*m+2*rho*t*r*m <
      1000*t*(r-t-1)*anchors.length := by
    have h := Nat.mul_lt_mul_of_pos_left margin (by decide : 0<2)
    convert h using 1 <;> ring
  rw [cancel] at scaledTotal
  omega

theorem independence (anchors : List A) (adj : V → A → Bool)
    (witnesses : List V) (m rho b t : Nat)
    (bBound : b+1 ≤ 85) (tBound : t ≤ 42) (room : t+1 ≤ b+1)
    (band : ∀ w ∈ witnesses, 1000*anchors.length ≤ 2000*degree anchors adj w+2*rho*m)
    (margin : 1000*chooseCount (b+1) 2*m+rho*t*(b+1)*m <
      500*t*(b+1-t-1)*anchors.length) :
    ∀ xs : List V, xs ⊆ witnesses → xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, x≠y → ¬ (m+1 ≤ codegree anchors adj x y)) → xs.length ≤ b := by
  apply independence_of_local_pairs (fun x y => m+1 ≤ codegree anchors adj x y) witnesses b
  intro ys subset distinct size
  exact strong_pair anchors adj ys m rho (b+1) t distinct size bBound tBound room
    (fun w hw => band w (subset hw)) margin

theorem strong_path_cover (anchors : List A) (adj : V → A → Bool)
    (witnesses : List V) (distinct : witnesses.Nodup) (bound a t : Nat)
    (aBound : a+1 ≤ 85) (tBound : t ≤ 42) (room : t+1 ≤ a+1)
    (majority : ∀ w ∈ witnesses, anchors.length ≤ 2*degree anchors adj w)
    (margin : 1000*chooseCount (a+1) 2*bound <
      500*t*(a+1-t-1)*anchors.length) :
    ∃ paths, Cover (StrongPathCover.Strong anchors adj bound) witnesses paths ∧ paths.length ≤ a := by
  have symmetric : ∀ {x y}, StrongPathCover.Strong anchors adj bound x y →
      StrongPathCover.Strong anchors adj bound y x := by
    intro x y h
    exact ⟨h.1.symm,by simpa [StrongPathCover.codegree_symm anchors adj y x] using h.2⟩
  apply cover_of_independence_bound symmetric witnesses distinct a
  intro xs subset nd independent
  apply independence anchors adj witnesses bound 0 a t aBound tBound room
    (by
      intro w hw
      have h := Nat.mul_le_mul_left 1000 (majority w hw)
      convert h using 1 <;> ring)
    (by simpa using margin) xs subset nd
  intro x hx y hy different large
  exact independent x hx y hy different ⟨different,large⟩

end Erdos556External.CoupledIncidence291

#print axioms Erdos556External.CoupledIncidence291.strong_pair
#print axioms Erdos556External.CoupledIncidence291.independence
#print axioms Erdos556External.CoupledIncidence291.strong_path_cover
