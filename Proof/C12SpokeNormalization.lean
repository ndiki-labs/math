module
import all C12ShortestRimContacts
import all C12RimCounting
import Mathlib.Data.Nat.Find

/-! Christian Hissibini, private. Normalize the contact set of an
actual exterior vertex of maximum rim degree by a circular relabelling. -/
namespace Erdos556External.C12SpokeNormalization

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed
open C12SkeletonProfiles
open RamseyC9 (cycleStep)
set_option autoImplicit false

private abbrev bad {k : Nat} := @C12ShortestRimContacts.banned k 2

theorem pair_compatible {n k : Nat} (G : Graph n) (r : Rim G k)
    (missing : ∀ j,12≤j → j<k → ¬G.ContainsCycle j) (x : Fin n) (fresh : outside r x) :
    compatible bad (touches r x) (touches r x) := by
  intro b hb c hc
  let d := C12ShortestRimContacts.offset b c
  have dir : cycleStep b d.val=c := by
    apply Fin.ext
    change (b.val+d.val)%k=c.val
    by_cases order : b.val≤c.val
    · have val : d.val=c.val-b.val := ite_eq_left order
      rw [val,show b.val+(c.val-b.val)=c.val by omega,Nat.mod_eq_of_lt c.isLt]
    have val : d.val=k+c.val-b.val := ite_eq_right order
    rw [val,show b.val+(k+c.val-b.val)=c.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt c.isLt]
  have opposite := shift_reverse b c d.isLt.le dir.symm
  apply decide_eq_false
  rintro (⟨long,less⟩ | ⟨positive,long,less⟩)
  · exact missing _ long less (addOne G r d.isLt x fresh b hb (dir.symm ▸ hc))
  exact missing _ long less (addOne G r (by omega : k-d.val<k) x fresh c hc (opposite ▸ hb))

def idx {k : Nat} (start i : Fin k) : Fin k := cycleStep start i.val

private theorem idx_step {k : Nat} (start i : Fin k) :
    idx start (Erdos556.next i)=Erdos556.next (idx start i) := by
  apply Fin.ext
  change (start.val+(i.val+1)%k)%k=((start.val+i.val)%k+1)%k
  rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

theorem idx_bijection {k : Nat} (start : Fin k) : Function.Bijective (idx start) := by
  have surj : Function.Surjective (idx start) := by
    intro i
    let d := C12ShortestRimContacts.offset start i
    refine ⟨d,Fin.ext ?_⟩
    change (start.val+d.val)%k=i.val
    by_cases order : start.val≤i.val
    · have val : d.val=i.val-start.val := ite_eq_left order
      rw [val,show start.val+(i.val-start.val)=i.val by omega,Nat.mod_eq_of_lt i.isLt]
    have val : d.val=k+i.val-start.val := ite_eq_right order
    rw [val,show start.val+(k+i.val-start.val)=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  exact ⟨Finite.injective_iff_surjective.mpr surj,surj⟩

def turned {k : Nat} (start : Fin k) (A : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun i=>idx start i∈A)

theorem card_turned {k : Nat} (start : Fin k) (A : Finset (Fin k)) :
    (turned start A).card=A.card := by
  let label : Fin k ≃ Fin k := Equiv.ofBijective (idx start) (idx_bijection start)
  have e : turned start A=A.map label.symm.toEmbedding := by
    ext i
    constructor
    · intro present
      have has := (Finset.mem_filter.mp present).2
      exact Finset.mem_map.mpr ⟨idx start i,has,label.symm_apply_apply i⟩
    intro present
    obtain ⟨a,belongs,equal⟩ := Finset.mem_map.mp present
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have atLabel : a=idx start i := (label.apply_symm_apply a).symm.trans (congrArg label equal)
    rwa [←atLabel]
  rw [e,Finset.card_map]

def shifted {n k : Nat} {G : Graph n} (r : Rim G k) (start : Fin k) : Rim G k where
  vertices := (⟨idx start,(idx_bijection start).1⟩ : Fin k ↪ Fin k).trans r.vertices
  follows i j h := by
    have e : j=Erdos556.next i := Fin.ext h
    subst j
    change G.adj (r.vertices (idx start i)) (r.vertices (idx start (Erdos556.next i)))=true
    rw [idx_step]
    exact r.follows _ _ rfl

theorem sameExterior {n k : Nat} {G : Graph n} (r : Rim G k) (start : Fin k) (x : Fin n) :
    outside (shifted r start) x ↔ outside r x := by
  constructor
  · intro fresh i
    obtain ⟨j,eq⟩ := (idx_bijection start).2 i
    intro hit
    apply fresh j
    change r.vertices (idx start j)=x
    rwa [eq]
  intro fresh j
  exact fresh (idx start j)

theorem actual_turned {n k : Nat} {G : Graph n} (r : Rim G k) (start : Fin k) (x : Fin n) :
    touches (shifted r start) x=turned start (touches r x) := by
  ext i
  rw [touches_iff]
  simp [turned,touches,shifted]

theorem maximum {n k : Nat} (G : Graph n) (r : Rim G k) (room : k<n) :
    ∃ x, outside r x ∧ ∀ y,outside r y → (touches r y).card≤(touches r x).card := by
  classical
  obtain ⟨x,fresh⟩ := C12RimCounting.choose_outside (r:=r) room
  let valid (m : Nat) := ∃ y,outside r y ∧ (touches r y).card=m
  have cap (y : Fin n) : (touches r y).card≤k := by
    simpa using Finset.card_le_univ (touches r y)
  obtain ⟨y,whereY,eq⟩ := Nat.findGreatest_spec (P:=valid) (cap x) ⟨x,fresh,rfl⟩
  refine ⟨y,whereY,?_⟩
  intro z whereZ
  rw [eq]
  exact Nat.le_findGreatest (P:=valid) (cap z) ⟨z,whereZ,rfl⟩

#print axioms pair_compatible
#print axioms maximum

end Erdos556External.C12SpokeNormalization
