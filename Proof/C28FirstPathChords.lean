module
public meta import Lean.PrivateName
import all C36PathGrowth
import all C47PrefixFanRecruit

namespace Erdos556External.C28FirstPathChords

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
set_option autoImplicit false
universe u

macro "c28PreviousAbsentChord%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C47PrefixFanRecruit `Erdos556External.C47PrefixFanRecruit.one_short))

theorem contacts_lt {V : Type u} (G : SimpleGraph V) {p : Nat} (P : Path G.Adj (p+1))
    (i j : Fin (p+1)) (separate : i≠j) (missing : ¬G.Adj (P.vertex i) (P.vertex j)) :
    contacts P (P.vertex i)+1≤p :=
  (c28PreviousAbsentChord%) G P i j separate missing

theorem absent_fans {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p) (absent : ¬C36PathGrowth.ExtendsShort P)
    (c₀ : G.Adj (P.vertex ⟨0,by omega⟩) (P.vertex ⟨2,by omega⟩))
    (c₁ : G.Adj (P.vertex ⟨1,by omega⟩) (P.vertex ⟨3,by omega⟩)) :
    (∀ x : Outside P, G.Adj (P.vertex ⟨0,by omega⟩) x.val → ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) ∧
      (∀ x : Outside P, G.Adj (P.vertex ⟨1,by omega⟩) x.val → ¬G.Adj x.val (P.vertex ⟨3,by omega⟩)) := by
  classical
  let a (n : Nat) (bound : n≤p) : Fin (p+1) := ⟨n,by omega⟩
  let i : Fin (p+1) := a 1 (by omega)
  let j : Fin (p+1) := a 2 (by omega)
  let perm := Equiv.swap i j
  have iAt : perm i=j := Equiv.swap_apply_left i j
  have jAt : perm j=i := Equiv.swap_apply_right i j
  have elsewhere (v : Fin (p+1)) (h₁ : v.val≠1) (h₂ : v.val≠2) : perm v=v :=
    Equiv.swap_apply_of_ne_of_ne (fun eq=>h₁ (congrArg Fin.val eq)) (fun eq=>h₂ (congrArg Fin.val eq))
  have first := elsewhere (a 0 (by omega)) (by change 0≠1;decide) (by change 0≠2;decide)
  have third := elsewhere (a 3 long) (by change 3≠1;decide) (by change 3≠2;decide)
  have final := elsewhere (Fin.last p) (by simp;omega) (by simp;omega)
  let T : Path G.Adj (p+1) := {
    vertex := P.vertex ∘ perm
    injective := P.injective.comp perm.injective
    step := by
      intro k
      change G.Adj (P.vertex (perm k.castSucc)) (P.vertex (perm k.succ))
      by_cases isZero : k.val=0
      · rw [show k.castSucc=a 0 (by omega) from Fin.ext isZero,
          show k.succ=i from Fin.ext (by change k.val+1=1;omega),first,iAt]
        exact c₀
      by_cases isOne : k.val=1
      · rw [show k.castSucc=i from Fin.ext isOne,
          show k.succ=j from Fin.ext (by change k.val+1=2;omega),iAt,jAt]
        exact (P.step ⟨1,by omega⟩).symm
      by_cases isTwo : k.val=2
      · rw [show k.castSucc=j from Fin.ext isTwo,
          show k.succ=a 3 long from Fin.ext (by change k.val+1=3;omega),jAt,third]
        exact c₁
      rw [elsewhere _ (by simpa) (by simpa),elsewhere _ (by change k.val+1≠1;omega)
        (by change k.val+1≠2;omega)]
      exact P.step k }
  have noExtension : ¬Extends T := by
    intro growth
    obtain ⟨k,lo,hi,R,start,finish⟩ := C36PathGrowth.of_extends growth
    apply absent
    exact ⟨k,lo,hi,R,start.trans (congrArg P.vertex first),finish.trans (congrArg P.vertex final)⟩
  have away (x : Outside P) (k : Fin (p+1)) : T.vertex k≠x.val := x.property (perm k)
  constructor
  · intro x x₀ x₂
    apply noExtension
    apply CommonNeighborExtension.consecutive (edge:=G.Adj) (fun _ _ e=>e.symm)
      T x.val (away x) (a 0 (by omega)) i rfl
    · change G.Adj x.val (P.vertex (perm (a 0 (by omega))))
      rw [first]; exact x₀.symm
    change G.Adj x.val (P.vertex (perm i))
    rw [iAt]; exact x₂
  intro x x₁ x₃
  apply noExtension
  apply CommonNeighborExtension.consecutive (edge:=G.Adj) (fun _ _ e=>e.symm)
    T x.val (away x) j (a 3 long) rfl
  · change G.Adj x.val (P.vertex (perm j))
    rw [jAt]; exact x₁.symm
  change G.Adj x.val (P.vertex (perm (a 3 long)))
  rw [third]; exact x₃

#print axioms absent_fans
end Erdos556External.C28FirstPathChords
