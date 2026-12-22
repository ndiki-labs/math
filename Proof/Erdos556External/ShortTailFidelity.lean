module
import all Erdos556External.ShortTailResidual
import all Erdos556External.ExteriorChainEar
import all Erdos556External.ShortTailProfiles

/-! Private #556, Christian Hissibini. Three-position bits are restricted
from actual adjacency. Cross-cover constraints are proved by real exterior
ears, not supplied as mathematical assumptions to the residual consumer.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ShortTailProfiles
set_option autoImplicit false

noncomputable def Prepared.shortCode {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) : Nat :=
  pack3 (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2)

theorem Prepared.short_covers {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) :
    covers3 (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2) := by
  have cover := P.contact_covers_path covers w inside
  exact ⟨cover.1,cover.2.1⟩

theorem Prepared.short_common_bits {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 3) :
    P.shortCommon u v i ↔ (P.blueContact u i.castSucc && P.blueContact v i.castSucc)=true := by
  constructor
  · intro common
    exact Bool.and_eq_true_iff.mpr
      ⟨(P.blueContact_true u i.castSucc).mpr common.1,(P.blueContact_true v i.castSucc).mpr common.2⟩
  · intro bits
    have pair := Bool.and_eq_true_iff.mp bits
    exact ⟨(P.blueContact_true u i.castSucc).mp pair.1,(P.blueContact_true v i.castSucc).mp pair.2⟩

theorem Prepared.short_missing_bits {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 3) (missing : ¬P.shortCommon u v i) :
    (P.blueContact u i.castSucc && P.blueContact v i.castSucc)=false := by
  cases value : (P.blueContact u i.castSucc && P.blueContact v i.castSucc)
  · rfl
  · exact False.elim (missing ((P.short_common_bits u v i).mpr value))

theorem Prepared.short_red_contact {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin 3) (absent : P.blueContact w i.castSucc=false) :
    (if P.red_first then G else H).Adj w (P.cycle (P.tailPosition i.castSucc)) := by
  rcases P.cover_red_blue covers w _ (P.outside w inside _) with red | blue
  · exact red
  · have present := (P.blueContact_true w i.castSucc).mpr blue
    rw [absent] at present
    contradiction

theorem Prepared.short_cross_cover {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (edge : (if P.red_first then G else H).Adj u v) :
    (P.blueContact u 0 || P.blueContact v 2)=true := by
  cases first : P.blueContact u 0
  · cases last : P.blueContact v 2
    · have ru := P.short_red_contact covers u uIn (0 : Fin 3) first
      have rv := P.short_red_contact covers v vIn (2 : Fin 3) last
      have far : cycleStep (P.tailPosition (0 : Fin 4)) 2=P.tailPosition (2 : Fin 4) := by
        unfold Prepared.tailPosition
        rw [cycleStep_add]
        apply congrArg (cycleStep P.window.base)
        change P.window.lastOffset+1+0+2=P.window.lastOffset+1+2
        omega
      have impossible := ExteriorChainEar.forbid_two_exterior_vertices P.four
        (if P.red_first then G else H) P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum
        (P.tailPosition 0) u v different (P.outside u uIn) (P.outside v vIn)
        ((if P.red_first then G else H).symmetric ru) edge (by rw [far];exact rv)
      exact False.elim impossible
    · rfl
  · simp only [Bool.true_or]

theorem Prepared.short_direct_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E)
    (missing : ∀ i : Fin 3,¬P.shortCommon u (P.window.outer 0) i ∧
      ¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i) :
    (P.shortCode u=2 ∧ P.shortCode (P.window.outer 0)=5 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=5) ∨
    (P.shortCode u=5 ∧ P.shortCode (P.window.outer 0)=2 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=2) := by
  exact direct_profiles
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1) (P.blueContact (P.window.outer 0) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.short_covers covers u inside) (P.short_covers covers _ (P.window.outer_mem 0))
    (P.short_covers covers _ (P.window.outer_mem _))
    (P.short_missing_bits _ _ 0 (missing 0).1) (P.short_missing_bits _ _ 1 (missing 1).1)
    (P.short_missing_bits _ _ 2 (missing 2).1) (P.short_missing_bits _ _ 0 (missing 0).2)
    (P.short_missing_bits _ _ 1 (missing 1).2) (P.short_missing_bits _ _ 2 (missing 2).2)

theorem Prepared.short_singleton_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 3)
    (first : P.shortCommon u (P.window.outer 0) z)
    (last : P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 3,P.shortCommon u (P.window.outer 0) i ∨
      P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (redFirst : (if P.red_first then G else H).Adj u (P.window.outer 0))
    (redLast : (if P.red_first then G else H).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    (P.shortCode u=2 ∧ P.shortCode (P.window.outer 0)=7 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=7) ∨
    (P.shortCode u=7 ∧ P.shortCode (P.window.outer 0)=2 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=2) := by
  have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
  have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  obtain ⟨i,lowerI,upperI,commonI⟩ := P.short_red_pair_contacts covers u _ inside
    (P.window.outer_mem 0) notFirst redFirst 0 (by omega)
  obtain ⟨j,lowerJ,upperJ,commonJ⟩ := P.short_red_pair_contacts covers u _ inside
    (P.window.outer_mem 0) notFirst redFirst 1 (by omega)
  have equalI := unique i (Or.inl commonI)
  have equalJ := unique j (Or.inl commonJ)
  have middle : z=(1 : Fin 3) := by
    have valueI := congrArg (fun k : Fin 3 => k.val) equalI
    have valueJ := congrArg (fun k : Fin 3 => k.val) equalJ
    exact Fin.ext (show z.val=1 by omega)
  rw [middle] at first last unique
  have miss (k : Fin 3) (different : k≠1) :
      ¬P.shortCommon u (P.window.outer 0) k ∧
      ¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) k :=
    ⟨fun common => different (unique k (Or.inl common)),
      fun common => different (unique k (Or.inr common))⟩
  have bitsFirst := Bool.and_eq_true_iff.mp ((P.short_common_bits _ _ 1).mp first)
  have bitsLast := Bool.and_eq_true_iff.mp ((P.short_common_bits _ _ 1).mp last)
  exact singleton_profiles
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1) (P.blueContact (P.window.outer 0) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.short_covers covers u inside) (P.short_covers covers _ (P.window.outer_mem 0))
    (P.short_covers covers _ (P.window.outer_mem _)) bitsFirst.1 bitsFirst.2 bitsLast.2
    (P.short_missing_bits _ _ 0 (miss 0 (by decide)).1)
    (P.short_missing_bits _ _ 2 (miss 2 (by decide)).1)
    (P.short_missing_bits _ _ 0 (miss 0 (by decide)).2)
    (P.short_missing_bits _ _ 2 (miss 2 (by decide)).2)
    (P.short_cross_cover covers u _ inside (P.window.outer_mem 0) notFirst redFirst)
    (P.short_cross_cover covers _ u (P.window.outer_mem 0) inside (Ne.symm notFirst)
      ((if P.red_first then G else H).symmetric redFirst))
    (P.short_cross_cover covers u _ inside (P.window.outer_mem _) notLast redLast)
    (P.short_cross_cover covers _ u (P.window.outer_mem _) inside (Ne.symm notLast)
      ((if P.red_first then G else H).symmetric redLast))

end Erdos556External.AlternatingCycleWindow
