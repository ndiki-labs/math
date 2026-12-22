module
import all C12ExteriorEar

/-! Christian Hissibini, private. Attach an exterior prefix to a short
arm of the reserved ear. The prefix and arm use disjoint vertex sets,
and the two clique labels are distinct. -/
namespace Erdos556External.C12ReservedEarArm

open RamseyC12 SimpleGraph C12CliqueEar C12ExteriorGeodesic
set_option autoImplicit false

abbrev Conn {n r : Nat} (G : Graph n) (f : Fin r→Fin n)
    (I : Set (Fin n)) (reserved : Set (Fin r)) :=
  MinimumConnection ((physicalGraph G).induce (I∪Set.range f)ᶜ)
    (fun u j=>G.adj u.val (f j)=true) (·∉reserved)

structure Arm {n r : Nat} (G : Graph n) (f : Fin r→Fin n) (I : Set (Fin n))
    (reserved : Set (Fin r)) (h : Nat) (positive : 1≤h) where
  path : Fin h→Fin n
  distinct : Function.Injective path
  interior : ∀ i,path i∈I
  target : Fin r
  targetReserved : target∈reserved
  edges : ∀ i j : Fin h,j.val=i.val+1 → G.adj (path i) (path j)=true
  leave : G.adj (path ⟨h-1,by omega⟩) (f target)=true

theorem ear_from_arm {n r h : Nat} {G : Graph n} {f : Fin r→Fin n}
    {I : Set (Fin n)} {reserved : Set (Fin r)} (C : Conn G f I reserved)
    (i : Nat) (inside : i≤C.walk.length) (positive : 1≤h)
    (W : Arm G f I reserved h positive) (clean : ∀ a,f a∉I)
    (edge : G.adj (C.walk.getVert i).val (W.path ⟨0,by omega⟩)=true) :
    Nonempty (Ear G f (i+1+h) (by omega)) := by
  obtain ⟨_,a,_,available,attach,_,_⟩ := C.pair
  let word (j : Fin (i+1+h)) : Fin n :=
    if left : j.val < i+1 then (C.walk.getVert j.val).val
    else W.path ⟨j.val-(i+1),by have hi:=j.isLt;omega⟩
  have inPrefix (j : Fin (i+1+h)) (short : j.val < i+1) :
      word j=(C.walk.getVert j.val).val := dite_eq_left short
  have inArm (j : Fin (i+1+h)) (long : ¬j.val < i+1) :
      word j=W.path ⟨j.val-(i+1),by have hi:=j.isLt;omega⟩ := dite_eq_right long
  have start : G.adj (f a) (word ⟨0,by omega⟩)=true := by
    rw [inPrefix _ (show 0 < i+1 by omega)]
    change G.adj (f a) (C.walk.getVert 0).val=true
    rw [C.walk.getVert_zero,G.symm]
    exact attach
  have stop : G.adj (word ⟨i+1+h-1,by omega⟩) (f W.target)=true := by
    rw [inArm _ (show ¬i+1+h-1 < i+1 by omega)]
    have last : (⟨i+1+h-1-(i+1),by omega⟩ : Fin h)=⟨h-1,by omega⟩ :=
      Fin.ext (show i+1+h-1-(i+1)=h-1 by omega)
    rw [last]
    exact W.leave
  have injective : Function.Injective word := by
    intro u v equal
    by_cases hu : u.val < i+1 <;> by_cases hv : v.val < i+1
    · rw [inPrefix u hu,inPrefix v hv] at equal
      exact Fin.ext (C.path.getVert_injOn (by omega : u.val≤C.walk.length)
        (by omega : v.val≤C.walk.length) (Subtype.ext equal))
    · rw [inPrefix u hu,inArm v hv] at equal
      exact ((C.walk.getVert u.val).property (Or.inl (equal.symm ▸ W.interior _))).elim
    · rw [inArm u hu,inPrefix v hv] at equal
      exact ((C.walk.getVert v.val).property (Or.inl (equal ▸ W.interior _))).elim
    rw [inArm u hu,inArm v hv] at equal
    have same := congrArg (fun z : Fin h=>z.val) (W.distinct equal)
    change u.val-(i+1)=v.val-(i+1) at same
    exact Fin.ext (by omega)
  have outside (u : Fin (i+1+h)) (j : Fin r) : word u≠f j := by
    by_cases short : u.val < i+1
    · rw [inPrefix u short]
      exact fun eq=>(C.walk.getVert u.val).property (Or.inr ⟨j,eq.symm⟩)
    rw [inArm u short]
    exact fun eq=>clean j (eq ▸ W.interior _)
  have steps (u v : Fin (i+1+h)) (next : v.val=u.val+1) : G.adj (word u) (word v)=true := by
    by_cases shortV : v.val < i+1
    · rw [inPrefix u (by omega),inPrefix v shortV]
      rw [next]
      exact C.walk.adj_getVert_succ (by omega)
    by_cases shortU : u.val < i+1
    · rw [inPrefix u shortU,inArm v shortV]
      have atJoin : u.val=i := by omega
      have firstArm : (⟨v.val-(i+1),by have bound:=v.isLt;omega⟩ : Fin h)=⟨0,by omega⟩ :=
        Fin.ext (show v.val-(i+1)=0 by omega)
      rw [atJoin,firstArm]
      exact edge
    rw [inArm u shortU,inArm v shortV]
    apply W.edges
    change v.val-(i+1)=u.val-(i+1)+1
    omega
  exact ⟨⟨a,W.target,(fun eq=>available (eq.symm ▸ W.targetReserved)),
    word,injective,outside,start,steps,stop⟩⟩

theorem no_early_arm {n r h : Nat} {G : Graph n} {f : Fin r→Fin n}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G)
    {I : Set (Fin n)} {reserved : Set (Fin r)} (C : Conn G f I reserved)
    (i : Nat) (inside : i≤C.walk.length) (positive : 1≤h)
    (W : Arm G f I reserved h positive) (clean : ∀ a,f a∉I)
    (lower : 13≤r+i+h+2) (upper : i+h+2≤11) :
    G.adj (C.walk.getVert i).val (W.path ⟨0,by omega⟩)≠true := by
  intro edge
  obtain ⟨E⟩ := ear_from_arm C i inside positive W clean edge
  exact no_long_ear G f once clique avoid _ E (by omega) (by omega)

#print axioms ear_from_arm
#print axioms no_early_arm

end Erdos556External.C12ReservedEarArm
