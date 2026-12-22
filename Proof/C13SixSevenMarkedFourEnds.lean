module
public meta import Lean.PrivateName
import all C13SixFourWalkBound
import all C13CliqueEightAnchors

/-! Christian Hissibini, private. On seven marked vertices, fixing
a four-edge path leaves only eight edges that cannot create another
four-edge endpoint by themselves. -/
namespace Erdos556External.C13SixSevenMarkedFourEnds

open RamseyC12 C13PathsOnDisjointSets
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def permit : Finset (Fin 7×Fin 7) := {(0,1), (1,2), (1,3), (2,3), (2,5), (2,6), (3,4), (5,6)}

private def words : Array (Array (List (Fin 7))) :=
  #[
    #[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 0, 2, 3, 4], [2, 1, 0, 3, 4], [1, 0, 4, 3, 2], [3, 2, 1, 0, 5], [3, 2, 1, 0, 6]],
    #[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2, 3, 4, 1, 0], [5, 1, 2, 3, 4], [6, 1, 2, 3, 4]],
    #[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [3, 4, 2, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
    #[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [5, 3, 2, 1, 0], [6, 3, 2, 1, 0]],
    #[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 2, 3, 4, 5], [1, 2, 3, 4, 6]],
    #[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
    #[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
  ]

private def word (a b : Fin 7) (k : Fin 5) : Fin 7 :=
  (((words[a.val]?.getD #[])[b.val]?.getD [])[k.val]?).getD 0

private def arc (x y : Fin 7) : Prop :=
  x.val+1=y.val ∧ y.val≤4 ∨ y.val+1=x.val ∧ x.val≤4

private instance (x y : Fin 7) : Decidable (arc x y) := by unfold arc;infer_instance

private theorem checks : ∀ a b : Fin 7,a<b→(a,b)∈permit ∨
    (Function.Injective (word a b) ∧ word a b 0≠0 ∧ word a b 0≠4 ∧
      ∀ i : Fin 4,
        let x := word a b i.castSucc
        let y := word a b i.succ
        arc x y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a)) := by decide +kernel

private theorem count_mono {α : Type} (L : List α) (a b : α→Bool)
    (sub : ∀ x∈L,a x=true→b x=true) : (L.filter a).length≤(L.filter b).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy=>sub y (List.mem_cons_of_mem _ hy))
    have head := sub x (List.mem_cons_self)
    simp only [List.filter_cons]
    cases ha : a x <;> cases hb : b x <;> simp [ha,hb] at head ⊢ <;> omega

macro "sevenMarkedExtend%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueEightAnchors name.getId))

theorem third {n : Nat} (G : Graph n) (H : Finset (Fin n)) (seven : H.card=7)
    (dense : 10<G.edgeCountIn H.toList) :
    ∃ x y z : Fin n,x≠y ∧ x≠z ∧ y≠z ∧
      (∀ a∈({x,y,z} : Finset (Fin n)),∃ b,Nonempty (On (relation G) 4 a b (↑H : Set (Fin n)))) := by
  classical
  have found : ∃ x y,Nonempty (On (relation G) 4 x y (↑H : Set (Fin n))) := by
    by_contra missing
    have free : C13SixFourWalkBound.Free G H := by
      intro x y path
      exact missing ⟨x,y,path⟩
    have bound := C13SixFourWalkBound.paid G H free
    omega
  obtain ⟨x,y,⟨P⟩⟩ := found
  let first : Fin 5 ↪ Fin n := ⟨P.path.vertex,P.path.injective⟩
  obtain ⟨u,uH,uFresh⟩ := (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.label_away) H first (by omega)
  let middle := (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.extend) first u uFresh
  obtain ⟨v,vH,vFresh⟩ := (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.label_away) H middle (by omega)
  let tag := (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.extend) middle v vFresh
  have tagOld (i : Fin 6) : tag i.castSucc=middle i :=
    (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.extend_old) middle v vFresh i
  have midOld (i : Fin 5) : middle i.castSucc=P.path.vertex i :=
    (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.extend_old) first u uFresh i
  have tagLast : tag (Fin.last 6)=v :=
    (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.extend_last) middle v vFresh
  have midLast : middle (Fin.last 5)=u :=
    (sevenMarkedExtend% Erdos556External.C13CliqueEightAnchors.extend_last) first u uFresh
  have mem (i : Fin 7) : tag i∈H := by
    induction i using Fin.lastCases with
    | last => exact tagLast.symm ▸ vH
    | cast j =>
      rw [tagOld]
      induction j using Fin.lastCases with
      | last => exact midLast.symm ▸ uH
      | cast k => exact (midOld k).symm ▸ P.contained k
  have all : (Finset.univ.map tag)=H := by
    apply Finset.eq_of_subset_of_card_le
    · intro q h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact mem i
    simp [seven]
  let F := G.induced tag tag.injective
  have paid : F.edgeCount=G.edgeCountIn H.toList := by
    rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced tag tag.injective]
    apply G.edgeCountIn_perm
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map tag.injective) H.nodup_toList).mpr
    intro x
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList,←all,Finset.mem_map,Finset.mem_univ]
  have step (a b : Fin 7) (good : arc a b) : F.adj a b=true := by
    have forward (c d : Fin 7) (successor : c.val+1=d.val) (room : d.val≤4) : F.adj c d=true := by
      let i : Fin 4 := ⟨c.val,by omega⟩
      have left : i.castSucc.castSucc.castSucc=c := Fin.ext rfl
      have right : i.succ.castSucc.castSucc=d := Fin.ext successor
      rw [←left,←right]
      change G.adj (tag i.castSucc.castSucc.castSucc) (tag i.succ.castSucc.castSucc)=true
      rw [tagOld,tagOld,midOld,midOld]
      exact P.path.consecutive i
    rcases good with ⟨order,h⟩|⟨order,h⟩
    · exact forward a b order h
    exact (F.symm _ _).trans (forward b a order h)
  have additional : ∃ a b : Fin 7,a<b ∧ F.adj a b=true ∧ (a,b)∉permit := by
    by_contra no
    have audited : ∀ e∈pairs 7,F.adj e.1 e.2=true→decide (e∈permit)=true := by
      intro e belonging val
      apply decide_eq_true
      by_contra bad
      have ord : e.1<e.2 := by
        obtain ⟨i,_,q⟩ := List.mem_flatMap.mp belonging
        obtain ⟨j,h,rfl⟩ := List.mem_map.mp q
        exact of_decide_eq_true (List.mem_filter.mp h).2
      exact no ⟨e.1,e.2,ord,val,bad⟩
    have upper := count_mono (pairs 7) (fun e=>F.adj e.1 e.2) (fun e=>decide (e∈permit)) audited
    change F.edgeCount≤((pairs 7).filter (fun e=>decide (e∈permit))).length at upper
    rw [show ((pairs 7).filter (fun e=>decide (e∈permit))).length=8 by decide +kernel,paid] at upper
    omega
  obtain ⟨a,b,order,actual,extra⟩ := additional
  rcases checks a b order with known|⟨once,notZero,notFour,adjacent⟩
  · exact (extra known).elim
  let z := tag (word a b 0)
  let new := tag (word a b (Fin.last 4))
  let Q : On (relation G) 4 z new (↑H : Set (Fin n)) := by
    refine ⟨⟨tag∘word a b,tag.injective.comp once,rfl,rfl,?_⟩,fun i=>mem _⟩
    intro i
    change F.adj (word a b i.castSucc) (word a b i.succ)=true
    rcases adjacent i with along|⟨one,two⟩|⟨one,two⟩
    · exact step _ _ along
    · rw [one,two]
      exact actual
    rw [one,two]
    exact (F.symm _ _).trans actual
  have leftEnd : tag 0=x := by
    rw [show (0:Fin 7)=(0:Fin 5).castSucc.castSucc by decide +kernel,tagOld,midOld]
    exact P.path.first
  have rightEnd : tag 4=y := by
    rw [show (4:Fin 7)=(4:Fin 5).castSucc.castSucc by decide +kernel,tagOld,midOld]
    exact P.path.last
  have xy : x≠y := fun eq=> (by decide : (0 : Fin 7)≠4) (tag.injective (leftEnd.trans (eq.trans rightEnd.symm)))
  have xz : x≠z := fun eq=>notZero (tag.injective (leftEnd.trans eq)).symm
  have yz : y≠z := fun eq=>notFour (tag.injective (rightEnd.trans eq)).symm
  let reversed : On (relation G) 4 y x (↑H : Set (Fin n)) :=
    ⟨P.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using P.contained i.rev⟩
  refine ⟨x,y,z,xy,xz,yz,?_⟩
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨y,⟨P⟩⟩
  · exact ⟨x,⟨reversed⟩⟩
  exact ⟨new,⟨Q⟩⟩

#print axioms third
end Erdos556External.C13SixSevenMarkedFourEnds
