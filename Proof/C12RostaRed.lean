module
import all C12RostaFrame
import all C12RostaProfiles

/-! Christian Hissibini, private. Project actual attachments on the
longest red rim to the checked profile constraints. -/
namespace Erdos556External.C12RostaRed

open RamseyC12 C12RostaFrame C12RostaProfiles C12SkeletonProfiles C12ShortCircumference
set_option autoImplicit false
set_option maxRecDepth 8192

def index {k : Nat} (start offset : Fin k) : Fin k :=
  ⟨(start.val+offset.val)%k,Nat.mod_lt _ (by have h:=start.isLt;omega)⟩

def offset {k : Nat} (start finish : Fin k) : Fin k :=
  ⟨(finish.val+k-start.val)%k,Nat.mod_lt _ (by have h:=start.isLt;omega)⟩

private theorem position_zero {k : Nat} (start : Fin k) (h : 0 < k) :
    index start ⟨0,h⟩=start := by
  apply Fin.ext
  simp only [index,Nat.add_zero,Nat.mod_eq_of_lt start.isLt]

private theorem position_one {k : Nat} (start : Fin k) (h : 1 < k) :
    index start ⟨1,h⟩=Erdos556.next start := rfl

private theorem index_step {k : Nat} (start j : Fin k) :
    index start (Erdos556.next j)=Erdos556.next (index start j) := by
  apply Fin.ext
  change (start.val+(j.val+1)%k)%k=((start.val+j.val)%k+1)%k
  rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

private theorem index_injective {k : Nat} (short : k=9 ∨ k=10 ∨ k=11) (s : Fin k) :
    Function.Injective (index s) := by
  intro i j equal
  have coincide := congrArg Fin.val equal
  change (s.val+i.val)%k=(s.val+j.val)%k at coincide
  apply Fin.ext
  have is := i.isLt
  have js := j.isLt
  have ss := s.isLt
  rcases short with rfl | rfl | rfl <;> omega

private theorem lands {k : Nat} (short : k=9 ∨ k=10 ∨ k=11) (i j : Fin k) :
    index i (offset i j)=j := by
  apply Fin.ext
  change (i.val+(j.val+k-i.val)%k)%k=j.val
  have is := i.isLt
  have js := j.isLt
  rcases short with rfl | rfl | rfl <;> omega

def rotate {n k : Nat} {G : Graph n} (r : Rim G k) (short : k=9 ∨ k=10 ∨ k=11)
    (s : Fin k) : Rim G k where
  vertices := (⟨index s,index_injective short s⟩ : Fin k ↪ Fin k).trans r.vertices
  follows i j step := by
    have eq : j=Erdos556.next i := Fin.ext step
    subst j
    change G.adj (r.vertices (index s i)) (r.vertices (index s (Erdos556.next i)))=true
    rw [index_step]
    exact r.follows _ _ rfl

def touches {n k : Nat} {G : Graph n} (r : Rim G k) (x : Fin n) : Finset (Fin k) :=
  Finset.univ.filter (fun i=>G.adj (r.vertices i) x=true)

theorem touches_iff {n k : Nat} {G : Graph n} (r : Rim G k) (x : Fin n) (i : Fin k) :
    i∈touches r x ↔ G.adj (r.vertices i) x=true := by simp [touches]

private theorem no_next {n k : Nat} (G : Graph n) (r : Rim G k) (short : k=9 ∨ k=10 ∨ k=11)
    (maximal : ¬(relation G).HasCycleAtLeast (k+1)) (x : Fin n) (fresh : outside r x)
    (a : Fin k) (start : a∈touches r x) (finish : Erdos556.next a∈touches r x) : False := by
  have first := (touches_iff r x a).mp start
  have last := (touches_iff r x _).mp finish
  apply maximal
  apply C12RostaFrame.grows_one G short (rotate r short a) x (fun i=>fresh _)
  · change G.adj (r.vertices (index a ⟨0,_⟩)) x=true
    rwa [position_zero]
  change G.adj (r.vertices (index a ⟨1,_⟩)) x=true
  rwa [position_one]

theorem valid {n k : Nat} (G : Graph n) (r : Rim G k) (short : k=9 ∨ k=10 ∨ k=11)
    (maximal : ¬(relation G).HasCycleAtLeast (k+1)) (x : Fin n) (fresh : outside r x) :
    compatible consecutive (touches r x) (touches r x) := by
  intro a ha b hb
  apply decide_eq_false
  intro near
  rcases near with eq | eq
  · exact no_next G r short maximal x fresh a ha (eq.symm ▸ hb)
  exact no_next G r short maximal x fresh b hb (eq.symm ▸ ha)

theorem forward_actual {n k : Nat} (G : Graph n) (r : Rim G k) (short : k=9 ∨ k=10 ∨ k=11)
    (maximal : ¬(relation G).HasCycleAtLeast (k+1)) (x y : Fin n)
    (xOut : outside r x) (yOut : outside r y) (different : x≠y) :
    forward (touches r x) (touches r y) := by
  apply (forward_iff _ _).mpr
  intro i hi j hj plusI plusJ
  by_contra! unequal
  let d := offset i j
  have zero := position_zero i (by omega : 0 < k)
  have matchJ : index i d=j := lands short i j
  have far : 2 ≤ d.val := by
    by_contra! small
    have cases : d.val=0 ∨ d.val=1 := by omega
    rcases cases with none | one
    · have eq : d=⟨0,by omega⟩ := Fin.ext none
      exact unequal (zero.symm.trans ((congrArg (index i) eq.symm).trans matchJ))
    have eq : d=⟨1,by omega⟩ := Fin.ext one
    have adjacent : Erdos556.next i=j := (position_one i (by omega)).symm.trans
      ((congrArg (index i) eq.symm).trans matchJ)
    exact no_next G r short maximal x xOut i hi (adjacent.symm ▸ hj)
  have spacing : d.val+1 < k := by
    by_contra! tooClose
    have zeroAgain : Erdos556.next d=(⟨0,by omega⟩ : Fin k) := by
      apply Fin.ext
      have less:=d.isLt
      change (d.val+1)%k=0
      rw [show d.val+1=k by omega,Nat.mod_self]
    have adjacent : Erdos556.next j=i := by
      rw [←matchJ,←index_step,zeroAgain,position_zero]
    exact no_next G r short maximal x xOut j hj (adjacent.symm ▸ hi)
  have grown := C12RostaFrame.grows_two G short (rotate r short i) d far spacing x y
    (fun a=>xOut _) (fun a=>yOut _) different
  have first : G.adj (r.vertices (index i ⟨0,by omega⟩)) x=true := by
    rw [position_zero]
    exact (touches_iff r x _).mp hi
  have third : G.adj (r.vertices (index i ⟨1,by omega⟩)) y=true :=
    (touches_iff r y _).mp plusI
  have fourth : G.adj (r.vertices (index i ⟨d.val+1,spacing⟩)) y=true := by
    have eq : (⟨d.val+1,spacing⟩ : Fin k)=Erdos556.next d := by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt spacing).symm
    rw [eq,index_step,matchJ]
    exact (touches_iff r y _).mp plusJ
  have secondEdge : G.adj (r.vertices (index i d)) x=true := by
    rw [matchJ]
    exact (touches_iff r x _).mp hj
  obtain ⟨len,large,cycle⟩ := grown first secondEdge third fourth
  exact maximal ⟨len,by omega,cycle⟩

theorem pair_actual {n k : Nat} (G : Graph n) (r : Rim G k) (short : k=9 ∨ k=10 ∨ k=11)
    (maximal : ¬(relation G).HasCycleAtLeast (k+1)) (x y : Fin n)
    (xOut : outside r x) (yOut : outside r y) :
    jointly (touches r x) (touches r y) := by
  by_cases equal : x=y
  · subst y
    constructor <;> apply (forward_iff _ _).mpr <;> intro i hi j hj plusI plusJ <;>
      exact (no_next G r short maximal x xOut i hi plusI).elim
  exact ⟨forward_actual G r short maximal x y xOut yOut equal,
    forward_actual G r short maximal y x yOut xOut (Ne.symm equal)⟩

#print axioms valid
#print axioms pair_actual

end Erdos556External.C12RostaRed
