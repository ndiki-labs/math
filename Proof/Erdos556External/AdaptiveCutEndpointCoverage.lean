module
import all Erdos556External.AdaptiveCutCaps

/-! Christian Hissibini, private. Cover every order in a bad interval by
the two bounding orders of its actual convex cell. Those two orders are
among the interval ends and the four stated changes of formula. -/
namespace Erdos556External.AdaptiveCutEndpointCoverage

open DiscreteConvexCutEnds AdaptiveCutCaps
set_option autoImplicit false

def endpoints (m s t lo hi : Nat) : List Nat :=
  [lo,hi,2*m-t,4*m-t,s-2*m,s-4*m]

private theorem piece {m C s x : Nat} (room : 2*C+1≤m) (base : 4*m≤s) (inside : x≤s) :
    ∃ l r : Nat,(l=0 ∨ l=2*m ∨ l=4*m) ∧ (r=2*m ∨ r=4*m ∨ r=s) ∧ l≤x ∧ x≤r ∧
      ∀ lo hi : Nat,l≤lo → hi≤r → Convex (cap m C) lo hi := by
  by_cases low : x≤2*m
  · exact ⟨0,2*m,Or.inl rfl,Or.inl rfl,Nat.zero_le _,low,fun _ _ _ high=>convex_small high⟩
  by_cases middle : x≤4*m
  · exact ⟨2*m,4*m,Or.inr (Or.inl rfl),Or.inr (Or.inl rfl),by omega,middle,
      fun _ _ lower upper=>convex_middle lower upper⟩
  exact ⟨4*m,s,Or.inr (Or.inr rfl),Or.inr (Or.inr rfl),by omega,inside,
    fun _ _ lower _=>convex_ramp room lower⟩

private theorem max_three (a b c : Nat) :
    max a (max b c)=a ∨ max a (max b c)=b ∨ max a (max b c)=c := by
  rcases max_choice a (max b c) with keep | compare
  · exact Or.inl keep
  rw [compare]
  exact Or.inr (max_choice b c)

private theorem min_three (a b c : Nat) :
    min a (min b c)=a ∨ min a (min b c)=b ∨ min a (min b c)=c := by
  rcases min_choice a (min b c) with keep | compare
  · exact Or.inl keep
  rw [compare]
  exact Or.inr (min_choice b c)

theorem check_interval {m C s t lo hi x bound : Nat}
    (room : 2*C+1≤m) (base : 4*m≤s) (fits : hi+t≤s)
    (lower : lo≤x) (upper : x≤hi)
    (checked : ∀ z∈endpoints m s t lo hi,lo≤z → z≤hi →
      cap m C (z+t)+cap m C (s-z)≤bound) :
    cap m C (x+t)+cap m C (s-x)≤bound := by
  obtain ⟨lA,rA,lShapeA,rShapeA,lBoundA,rBoundA,cvA⟩ :=
    piece (x := x+t) room base (by omega)
  obtain ⟨lB,rB,lShapeB,rShapeB,lBoundB,rBoundB,cvB⟩ :=
    piece (x := s-x) room base (by omega)
  let L := max lo (max (lA-t) (s-rB))
  let U := min hi (min (rA-t) (s-lB))
  have lInside : lo≤L ∧ L≤x := by
    dsimp only [L]
    simp only [max_le_iff]
    have first : lo≤max lo (max (lA-t) (s-rB)) := le_max_left _ _
    exact ⟨first,lower,by omega,by omega⟩
  have rInside : x≤U ∧ U≤hi := by
    dsimp only [U]
    simp only [le_min_iff]
    have last : min hi (min (rA-t) (s-lB))≤hi := min_le_left _ _
    exact ⟨⟨upper,by omega,by omega⟩,last⟩
  have lAnchor : L∈endpoints m s t lo hi := by
    rcases max_three lo (lA-t) (s-rB) with before | middle | after
    · change L=lo at before
      simp [endpoints,before]
    · change L=lA-t at middle
      rcases lShapeA with shape | shape | shape
      · have first : L=lo := by rw [shape] at middle;omega
        simp [endpoints,first]
      · rw [shape] at middle
        simp [endpoints,middle]
      · rw [shape] at middle
        simp [endpoints,middle]
    change L=s-rB at after
    rcases rShapeB with shape | shape | shape
    · rw [shape] at after
      simp [endpoints,after]
    · rw [shape] at after
      simp [endpoints,after]
    · have first : L=lo := by rw [shape] at after;omega
      simp [endpoints,first]
  have uAnchor : U∈endpoints m s t lo hi := by
    rcases min_three hi (rA-t) (s-lB) with before | middle | after
    · change U=hi at before
      simp [endpoints,before]
    · change U=rA-t at middle
      rcases rShapeA with shape | shape | shape
      · rw [shape] at middle
        simp [endpoints,middle]
      · rw [shape] at middle
        simp [endpoints,middle]
      · have last : U=hi := by rw [shape] at middle;omega
        simp [endpoints,last]
    change U=s-lB at after
    rcases lShapeB with shape | shape | shape
    · have last : U=hi := by rw [shape] at after;omega
      simp [endpoints,last]
    · rw [shape] at after
      simp [endpoints,after]
    · rw [shape] at after
      simp [endpoints,after]
  have L1 : lA≤L+t := by
    have lower := (le_max_left (lA-t) (s-rB)).trans (le_max_right lo _)
    change lA-t≤L at lower
    omega
  have U1 : U+t≤rA := by
    have upper := (min_le_right hi (min (rA-t) (s-lB))).trans (min_le_left _ _)
    change U≤rA-t at upper
    omega
  have L2 : s-L≤rB := by
    have lower := (le_max_right (lA-t) (s-rB)).trans (le_max_right lo _)
    change s-rB≤L at lower
    omega
  have U2 : lB≤s-U := by
    have upper := (min_le_right hi (min (rA-t) (s-lB))).trans (min_le_right _ _)
    change U≤s-lB at upper
    omega
  exact of_endcaps (f := fun z => cap m C (z+t)+cap m C (s-z))
    (glued (total := s) (separator := t) (by omega) (cvA _ _ L1 U1) (cvB _ _ U2 L2))
    lInside.2 rInside.1 (checked L lAnchor lInside.1 (by omega))
    (checked U uAnchor (by omega) rInside.2)

#print axioms check_interval

end Erdos556External.AdaptiveCutEndpointCoverage
