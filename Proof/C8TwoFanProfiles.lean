module
public meta import Lean.PrivateName
import all C8TwoFanCycle
import all C8FastRimProfiles

/-! Christian Hissibini, private. Normalize two exterior attachment sets
on the same rim while preserving both of their contact counts. -/
namespace Erdos556External.C8TwoFanProfiles
open RamseyC9 ExteriorBlockReduction C8AnchorProfile C8FastRimProfiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "profileFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8AnchorProfile h.getId))

private theorem pairRotateZero {m : Nat} (i : Fin m) : cycleStep i 0=i := by
  exact (profileFact% Erdos556External.C8AnchorProfile.rotateZero) i

private theorem pairRotateNext {m : Nat} (i j : Fin m) :
    cycleStep i (cycleStep j 1).val=cycleStep (cycleStep i j.val) 1 := by
  exact (profileFact% Erdos556External.C8AnchorProfile.rotateNext) i j

theorem rotate_profile {n m k : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 9≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (positive : 1≤k) (attaches : k≤G.neighbourCountOn f x) :
    ∃ g : Fin m → Fin n,Function.Injective g ∧ (∀ i,G.Adj (g i) (g (cycleStep i 1))) ∧
      (∀ i,x≠g i) ∧ (∀ y, G.neighbourCountOn g y=G.neighbourCountOn f y) ∧
      (∀ y,(∀ i,y≠f i) → ∀ i,y≠g i) ∧
      ∃ profile ∈ C8AnchorProfile.normalized m k,∀ i∈profile,G.Adj x (g i) := by
  classical
  let hit (i : Fin m) := decide (G.Adj x (f i))
  have one : 1≤(List.finRange m).countP hit := by
    rw [Graph.neighbourCountOn_eq_countP] at attaches
    exact positive.trans attaches
  obtain ⟨first,actual⟩ : ∃ i,G.Adj x (f i) := by
    by_contra no
    have zero : (List.finRange m).countP hit=0 := List.countP_eq_zero.mpr
      (fun i _ h=>no ⟨i,of_decide_eq_true h⟩)
    omega
  let rotate (i : Fin m) := cycleStep first i.val
  let g := f ∘ rotate
  have rotInj : Function.Injective rotate := cycleRotation_injective first
  have gInj : Function.Injective g := once.comp rotInj
  have along (i : Fin m) : G.Adj (g i) (g (cycleStep i 1)) := by
    change G.Adj (f (rotate i)) (f (cycleStep first (cycleStep i 1).val))
    rw [pairRotateNext]
    exact rim _
  have rotPerm := (anchorBrandtFact% RamseyC9.spanning_labels_perm) rotate rotInj
  have counts (y : Fin n) : G.neighbourCountOn g y=G.neighbourCountOn f y := by
    rw [Graph.neighbourCountOn_eq_countP,Graph.neighbourCountOn_eq_countP]
    change (List.finRange m).countP ((G.neighbourProfile f y) ∘ rotate)=_
    rw [←List.countP_map,rotPerm.countP_eq]
  let all := (List.finRange m).filter (fun i=>decide (G.Adj x (g i)))
  have count : all.length=(List.finRange m).countP hit := by
    change ((List.finRange m).filter (fun i=>decide (G.Adj x (g i)))).length=_
    rw [←List.countP_eq_length_filter]
    change (List.finRange m).countP (hit ∘ rotate)=_
    rw [←List.countP_map,rotPerm.countP_eq]
  let zero : Fin m := ⟨0,by omega⟩
  have zeroHit : G.Adj x (g zero) := by
    change G.Adj x (f (cycleStep first 0))
    rw [pairRotateZero]
    exact actual
  have memZero : zero∈all := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true zeroHit⟩
  let tail := (all.erase zero).take (k-1)
  let profile := zero::tail
  have sub : tail⊆all.erase zero := (List.take_sublist _ _).subset
  have ndAll : all.Nodup := (List.nodup_finRange _).filter _
  have lenAll : k≤all.length := by
    rw [Graph.neighbourCountOn_eq_countP] at attaches
    change k≤(List.finRange m).countP hit at attaches
    omega
  have backwards : k-1≤(all.erase zero).length := by
    rw [List.length_erase_of_mem memZero]
    omega
  have lenTail : tail.length=k-1 := by simp [tail,Nat.min_eq_left backwards]
  have len : profile.length=k := by simp only [profile,List.length_cons,lenTail];omega
  have sorted : profile.Pairwise (· < ·) := by
    have sortedAll : all.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
    apply List.pairwise_cons.mpr
    refine ⟨?_,((sortedAll.sublist List.erase_sublist).sublist (List.take_sublist _ _))⟩
    intro i mem
    have nz : i≠zero := fun e=>ndAll.not_mem_erase (e ▸ sub mem)
    change 0 < i.val
    by_contra h
    apply nz
    apply Fin.ext
    change i.val=0
    omega
  have required (i : Fin m) (mem : i∈profile) : G.Adj x (g i) := by
    rcases List.mem_cons.mp mem with rfl|inside
    · exact zeroHit
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase (sub inside))).2
  have pairs : profile.Pairwise (fun i j=>C8FastRimProfiles.gap i j=true) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ia ib hb
    have left := required _ (List.getElem_mem ia)
    have right := required _ (List.getElem_mem ib)
    let i := profile[a]
    let j := profile[b]
    change (!(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i)))=true
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro conflict
    rcases conflict with first|second|third|fourth
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G g (by omega) gInj along longest (fun j=>away (rotate j)) _ left (first.symm ▸ right)
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G g (by omega) gInj along longest (fun j=>away (rotate j)) _ right (second.symm ▸ left)
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noSix)
        G g (by omega) gInj along avoid (fun j=>away (rotate j)) _ left (third.symm ▸ right)
    exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noSix)
      G g (by omega) gInj along avoid (fun j=>away (rotate j)) _ right (fourth.symm ▸ left)
  have membership : profile∈C8AnchorProfile.normalized m k := by
    have zeroPos : 0<((List.finRange m).take 1).length := by simp [List.length_take];omega
    have atZero : ((List.finRange m).take 1)[0]'zeroPos=zero := by
      apply Fin.ext
      simp [List.getElem_take,zero]
    have zeroMem : zero∈(List.finRange m).take 1 := atZero ▸ List.getElem_mem zeroPos
    have tailAbove (i : Fin m) (mem : i∈tail) : 1 ≤ i.val := (List.pairwise_cons.mp sorted).1 i mem
    have tailInside : tail∈C8AnchorProfile.increasing m (k-1) 1 := by
      simpa only [lenTail] using (profileFact% Erdos556External.C8AnchorProfile.covered) tail 1 tailAbove (List.pairwise_cons.mp sorted).2
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨zero,zeroMem,List.mem_map.mpr ⟨tail,tailInside,rfl⟩⟩,decide_eq_true pairs⟩
  exact ⟨g,gInj,along,fun j=>away (rotate j),counts,fun _ h j=>h (rotate j),profile,membership,required⟩

theorem second_profile {n m k : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 9≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (attaches : k≤G.neighbourCountOn f x) :
    ∃ profile ∈ patterns k (List.finRange m),∀ i∈profile,G.Adj x (f i) := by
  classical
  let hit (i : Fin m) := decide (G.Adj x (f i))
  let all := (List.finRange m).filter hit
  let profile := all.take k
  have sizeAll : k≤all.length := by
    rw [Graph.neighbourCountOn_eq_countP] at attaches
    rwa [←List.countP_eq_length_filter]
  have size : profile.length=k := by simp [profile,List.length_take,Nat.min_eq_left sizeAll]
  have included : profile⊆all := (List.take_sublist k all).subset
  have hit' (i : Fin m) (mem : i∈profile) : G.Adj x (f i) :=
    of_decide_eq_true (List.mem_filter.mp (included mem)).2
  have sorted : profile.Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter hit).sublist (List.take_sublist k all)
  have space : profile.Pairwise (fun a b=>gap a b=true) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ia ib hb
    have left := hit' _ (List.getElem_mem ia)
    have right := hit' _ (List.getElem_mem ib)
    let i := profile[a]
    let j := profile[b]
    change (!(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i)))=true
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro conflict
    rcases conflict with first|second|third|fourth
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away _ left (first.symm ▸ right)
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away _ right (second.symm ▸ left)
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noSix)
        G f (by omega) once rim avoid away _ left (third.symm ▸ right)
    exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noSix)
      G f (by omega) once rim avoid away _ right (fourth.symm ▸ left)
  have combined : profile.Pairwise (fun i j=>admissible i j=true) :=
    (sorted.and space).imp (fun h=>by simp [admissible,h.1,h.2])
  have member := full profile (List.finRange m) (fun i _=>List.mem_finRange i) combined
  rw [size] at member
  exact ⟨profile,member,hit'⟩

def word {m : Nat} (split : Nat) (a b c d e f : Fin m) (i : Fin 8) : C8TwoFanCycle.Vertex m :=
  let left := [a,b,c,d,e,f]
  let path := Sum.inl (0 : Fin 2) :: ((left.take (split+1)).map Sum.inr) ++
    Sum.inl (1 : Fin 2) :: ((left.drop (split+1)).map Sum.inr)
  path[i.val]?.getD (Sum.inl 0)

structure Second (m : Nat) (A : List (Fin m)) where
  profile : List (Fin m)
  word : Fin 8 → C8TwoFanCycle.Vertex m
  valid : C8TwoFanCycle.Valid A profile word

structure First (m : Nat) (k : Nat) where
  profile : List (Fin m)
  comparisons : List (Second m profile)
  complete : patterns k (List.finRange m)⊆comparisons.map Second.profile

theorem excludes {n m k : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 9≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (u v : Fin n) (different : u≠v) (uOff : ∀ i,u≠f i) (vOff : ∀ i,v≠f i)
    (positive : 1≤k) (manyU : k≤G.neighbourCountOn f u) (manyV : k≤G.neighbourCountOn f v)
    (records : List (First m k)) (complete : C8FastRimProfiles.normalized m k⊆records.map First.profile) :
    False := by
  obtain ⟨g,inj,edges,off,counts,off',A,aMem,first⟩ :=
    rotate_profile G f lo once rim longest avoid u uOff positive manyU
  obtain ⟨B,bMem,second⟩ := second_profile G g lo inj edges longest avoid v (off' _ vOff)
    (show k≤G.neighbourCountOn g v from (counts v).symm ▸ manyV)
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp (complete (C8FastRimProfiles.covers m k aMem))
  obtain ⟨chosen,_,rfl⟩ := List.mem_map.mp (row.complete bMem)
  exact C8TwoFanCycle.excludes G g inj edges u v different off (off' _ vOff)
    row.profile chosen.profile first second chosen.valid (Or.inl rfl) avoid longest

#print axioms excludes
end Erdos556External.C8TwoFanProfiles
