module
import all Erdos556External.OddFixedSeparator188

/-! Christian Hissibini, private. Exact length and cardinality bounds
for the genuine two components at the fixed odd ramp. -/
namespace Erdos556External.OddFixedSeparatorLengths188

open Erdos556 VariableHereditaryCore OddFixedSeparator188
set_option autoImplicit false

abbrev D {m : Nat} {colour : EdgeColouring (8*m+1)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) : Nat := (K.vertices.length+3)/4

abbrev lower (m a : Nat) : Nat := max 1 (2*m-(a+2))
abbrev upper (m : Nat) : Nat := 2*m-5

theorem basic_bounds {m : Nat} (large : 184≤m)
    {colour : EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K) :
    m+1≤D K ∧ D K≤2*m+1 ∧ D K-5≤Nat.card cut.A ∧
      Nat.card cut.B+24≤3*D K ∧ 5≤Nat.card cut.A ∧ 5≤Nat.card cut.B := by
  have lo := K.lower
  have hi := K.upper
  have bound := cut.aOrder
  have mass := cut.mass
  have few := cut.few
  have order := cut.ordered
  dsimp only [D] at *
  omega

theorem small_side_degree {m : Nat} (large : 184≤m)
    {colour : EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K) (v : cut.A) :
    Nat.card cut.A+2≤2*(@TwoPathExtension.degree cut.A (Fintype.ofFinite cut.A) cut.A.toSimpleGraph.Adj v) := by
  have a := cut.aDegree v
  have mass := cut.mass
  have order := cut.ordered
  have few := cut.few
  omega

theorem large_side_degree {m : Nat} (large : 184≤m)
    {colour : EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K) (v : cut.B) :
    D K-6≤@TwoPathExtension.degree cut.B (Fintype.ofFinite cut.B) cut.B.toSimpleGraph.Adj v := by
  have degree := cut.bDegree v
  have few := cut.few
  dsimp only [D]
  omega

theorem large_side_bounds {m : Nat} (large : 184≤m)
    {colour : EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K) :
    Nat.card cut.B<3*(D K-6+1) ∧ Nat.card cut.B+3<2*(D K-6)+(D K-6) := by
  have base := basic_bounds large K cut
  omega

/-- If the minimum-degree path bound is insufficient, the stronger
edge-budget branch uses only these four narrowed orders. -/
theorem high_lower_bounds {m : Nat} (large : 184≤m)
    {colour : EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K)
    (above : D K-6<lower m (Nat.card cut.A)) :
    Nat.card cut.A≤m+2 ∧ D K≤m+4 ∧ Nat.card cut.B≤3*m-12 ∧
      lower m (Nat.card cut.A)≤m+2 := by
  obtain ⟨low,hi,aLo,bHi,_,_⟩ := basic_bounds large K cut
  have main : lower m (Nat.card cut.A)=2*m-(Nat.card cut.A+2) := by
    have positive : 1≤2*m-(Nat.card cut.A+2) := by dsimp only [lower] at above;omega
    exact max_eq_right positive
  rw [main] at above ⊢
  omega

/-- A path above the upper cutoff has room for the central shortcut.
Trimming its midpoint to an integer gives both tails at most h. -/
theorem central_segment {m : Nat} (large : 184≤m)
    {colour : EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K)
    {p : Nat} (tooLong : upper m<p) (fits : p<Nat.card cut.B) :
    ∃ r : Nat, let h := D K-6
      3≤h ∧ r≤h ∧ r+h≤p ∧ p≤r+2*h ∧ lower m (Nat.card cut.A)+h≤p+1 ∧ h+1≤p := by
  obtain ⟨dLow,dHigh,aLow,bHigh,_,_⟩ := basic_bounds large K cut
  let h := D K-6
  let r := (p-h)/2
  have lo : h+1≤p := by dsimp only [h,upper] at *;omega
  have hi : p≤3*h := by dsimp only [h] at *;omega
  have ell : lower m (Nat.card cut.A)+h≤p+1 := by
    dsimp only [lower,upper,h] at *
    omega
  refine ⟨r,?_⟩
  dsimp only
  change 3≤h ∧ r≤h ∧ r+h≤p ∧ p≤r+2*h ∧ lower m (Nat.card cut.A)+h≤p+1 ∧ h+1≤p
  have eq : r=(p-h)/2 := rfl
  exact ⟨by dsimp only [h];omega,by omega,by omega,by omega,ell,lo⟩


#print axioms central_segment

end Erdos556External.OddFixedSeparatorLengths188
