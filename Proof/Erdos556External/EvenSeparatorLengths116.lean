module
import all Erdos556External.EvenSeparatorStructure116

/-! Christian Hissibini. Exact degree and position margins in the
relaxed r75 core with two length-two links across its minimum cut. -/
namespace Erdos556External.EvenSeparatorLengths116

open Erdos556 EvenRelaxedCore116 EvenSeparatorStructure116
set_option autoImplicit false

abbrev D {k : Nat} {colour : EdgeColouring (8*k-3)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) : Nat := (K.vertices.length+1)/4

abbrev lower (k a : Nat) : Nat := max 1 (2*k-(a+3))
abbrev upper (k : Nat) : Nat := 2*k-6

theorem basic_bounds {k : Nat} (large : 116≤k)
    {colour : EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) :
    k-1≤D K ∧ D K≤2*k-1 ∧ D K-4≤Nat.card cut.A ∧
      Nat.card cut.B+19≤3*D K ∧ 5≤Nat.card cut.A ∧ 5≤Nat.card cut.B := by
  have lo := K.lower
  have hi := K.upper
  have bound := cut.aOrder
  have mass := cut.mass
  have few := cut.few
  have order := cut.ordered
  have offsetLower : 19≤offset k := by unfold offset;omega
  dsimp only [D] at *
  omega

theorem small_side_degree {k : Nat} (large : 116≤k)
    {colour : EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) (v : cut.A) :
    Nat.card cut.A+2≤2*(@TwoPathExtension.degree cut.A (Fintype.ofFinite cut.A) cut.A.toSimpleGraph.Adj v) := by
  have a := cut.aDegree v
  have mass := cut.mass
  have order := cut.ordered
  have few := cut.few
  have offsetLower : 19≤offset k := by unfold offset;omega
  omega

theorem large_side_degree {k : Nat} (large : 116≤k)
    {colour : EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) (v : cut.B) :
    D K-5≤@TwoPathExtension.degree cut.B (Fintype.ofFinite cut.B) cut.B.toSimpleGraph.Adj v := by
  have degree := cut.bDegree v
  have few := cut.few
  have offsetLower : 19≤offset k := by unfold offset;omega
  dsimp only [D]
  omega

theorem large_side_bounds {k : Nat} (large : 116≤k)
    {colour : EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) :
    Nat.card cut.B<3*(D K-5+1) ∧ Nat.card cut.B+3<2*(D K-5)+(D K-5) := by
  have base := basic_bounds large K cut
  omega

/-- If the minimum-degree path bound is insufficient, the stronger
edge-budget branch uses only these four narrowed orders. -/
theorem high_lower_bounds {k : Nat} (large : 116≤k)
    {colour : EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K)
    (above : D K-5<lower k (Nat.card cut.A)) :
    Nat.card cut.A≤k+2 ∧ D K≤k+2 ∧ Nat.card cut.B≤3*k-13 ∧
      lower k (Nat.card cut.A)≤k+2 := by
  obtain ⟨low,hi,aLo,bHi,_,_⟩ := basic_bounds large K cut
  have main : lower k (Nat.card cut.A)=2*k-(Nat.card cut.A+3) := by
    have positive : 1≤2*k-(Nat.card cut.A+3) := by dsimp only [lower] at above;omega
    exact max_eq_right positive
  rw [main] at above ⊢
  omega

/-- A path above the upper cutoff has room for the central shortcut.
Trimming its midpoint to an integer gives both tails at most h. -/
theorem central_segment {k : Nat} (large : 116≤k)
    {colour : EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K)
    {p : Nat} (tooLong : upper k<p) (fits : p<Nat.card cut.B) :
    ∃ r : Nat, let h := D K-5
      3≤h ∧ r≤h ∧ r+h≤p ∧ p≤r+2*h ∧ lower k (Nat.card cut.A)+h≤p+1 ∧ h+1≤p := by
  obtain ⟨dLow,dHigh,aLow,bHigh,_,_⟩ := basic_bounds large K cut
  let h := D K-5
  let r := (p-h)/2
  have lo : h+1≤p := by dsimp only [h,upper] at *;omega
  have hi : p≤3*h := by dsimp only [h] at *;omega
  have ell : lower k (Nat.card cut.A)+h≤p+1 := by
    dsimp only [lower,upper,h] at *
    omega
  refine ⟨r,?_⟩
  dsimp only
  change 3≤h ∧ r≤h ∧ r+h≤p ∧ p≤r+2*h ∧ lower k (Nat.card cut.A)+h≤p+1 ∧ h+1≤p
  have eq : r=(p-h)/2 := rfl
  exact ⟨by dsimp only [h];omega,by omega,by omega,by omega,ell,lo⟩

#check high_lower_bounds
#print axioms high_lower_bounds
#check central_segment
#print axioms central_segment

end Erdos556External.EvenSeparatorLengths116
