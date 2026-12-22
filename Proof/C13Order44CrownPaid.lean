module
public meta import Lean.PrivateName
import all C13Order44CrownEmbedding

/-! Christian Hissibini, private. Transport reflected contact rows and path conflicts
to the actual exterior of the clique and its return. -/
namespace Erdos556External.C13Order44CrownPaid

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row by_image)
open C13SmallCliqueEarGeometry (slots witnessed separated)
open C12ShortCircumference (relation)
open C13Order49AnchorWindows (contacts contact_iff)
open C13Order44CrownModel (V len clique width graph admissible lineBound noSingle connects)
open C13PathsOnDisjointSets (On connect closes)
open C13Order44CrownEmbedding (ModeOf embedding put range_embedding line crown imagesLine imagesCrown cliqueMap)
open Erdos556.OddWindows (Path)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def support {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m) (z : Fin n) : List (V m) :=
  (List.finRange (width m)).filter (fun i => G.adj z (embedding h i))

private theorem fresh {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    {z : Fin n} (out : z∈exterior T) : z∉Set.range (embedding h) := by
  rw [range_embedding]
  rintro (line|clique)
  · exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out line
  exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out clique

theorem contactCount {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m) (z : Fin n) :
    (support h z).length=(row G (cliqueSet T.vertices∪pathSet T) z).card := by
  have same : Finset.univ.map (embedding h)=cliqueSet T.vertices∪pathSet T := by
    ext x
    have h : x∈Finset.univ.map (embedding h)↔x∈Set.range (embedding h) := by simp [Set.mem_range]
    rw [h,range_embedding,Set.mem_union,Finset.mem_union,C13CliqueNineShortBudget.in_clique]
    simp [pathSet,Set.mem_range,or_comm]
  have ls : (support h z).toFinset=Finset.univ.filter (fun i=>G.adj z (embedding h i)=true) := by
    ext i
    simp [support]
  have unique : (support h z).Nodup := (List.nodup_finRange _).filter _
  rw [←List.toFinset_card_of_nodup unique,ls,←same,by_image]

private theorem support_subset {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    {z : Fin n} {S : List (V m)} (sub : S.Sublist (support h z)) : S.Sublist (List.finRange (width m)) :=
  sub.trans List.filter_sublist

private theorem member {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    {z : Fin n} {S : List (V m)} (sub : S.Sublist (support h z)) {j : V m} (here : j∈S) :
    j∈contacts G (embedding h) z :=
  (contact_iff G _ _ _).mpr (List.mem_filter.mp (sub.subset here)).2

macro "fixedCore%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49AnchorWindows name.getId))

private theorem conflictOn {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4}
    (h : ModeOf T m) {x y : Fin n} {s ell : Nat}
    (P : On (relation G) s x y (↑(exterior T) : Set (Fin n))) (lo : 6≤ell) (hi : ell≤11)
    (size : ell+s+2=13) (avoid : ¬G.ContainsCycle 13)
    {a b : V m} (ha : a∈contacts G (embedding h) x) (hb : b∈contacts G (embedding h) y)
    (found : connects m ell a b=true) : False := by
  obtain ⟨core⟩ := C13Order44CrownModel.path m ell lo hi a b found
  let C := (fixedCore% Erdos556External.C13Order49AnchorWindows.lift_core)
    G (graph m) (embedding h) (fun e=>C13Order44CrownEmbedding.edges h e) core
  have apart : Disjoint (Set.range (embedding h)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun z hits out=>fresh h out hits)
  let W : On (relation G) s y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>P.contained (Fin.rev j)⟩
  let joined := connect C W apart ((relation G).symmetric ((contact_iff G _ _ _).mp hb))
  have cycle := closes G joined ((contact_iff G _ _ _).mp ha)
  have exactLength : ell+1+s+1=13 := by omega
  exact avoid (exactLength ▸ cycle)

private theorem permitted {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    {z : Fin n} (out : z∈exterior T) {S : List (V m)} (sub : S.Sublist (support h z)) (avoid : ¬G.ContainsCycle 13) :
    C13Order44CrownModel.row m S=true := by
  classical
  have awayK := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out
  have awayP := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out
  have kBound := (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
    G T.vertices T.complete T.maximal awayK
  have slot (j : V m) (here : j∈S) (fits : j.val≤len m) : j.val∈slots T.route z := by
    let i : Fin (len m+1) := ⟨j.val,by omega⟩
    have shape : line i=j := Fin.ext rfl
    have adj := (contact_iff G (embedding h) z j).mp (member h sub here)
    rw [←shape] at adj
    change G.adj z (put h (line i))=true at adj
    rw [imagesLine] at adj
    exact (witnessed T.route z j.val).mpr ⟨finCongr (congrArg (·+1) h.length) i,rfl,adj⟩
  let K : Fin (C13SmallCliqueMarkedBlocks.clique T.a) ↪ V m :=
    (cliqueMap h).symm.toEmbedding.trans ⟨crown,fun i j eq=>Fin.ext (by
      have same := congrArg Fin.val eq
      change len m+1+i.val=len m+1+j.val at same
      omega)⟩
  let right := S.filter (fun i=>len m < i.val)
  have reduced : right.toFinset⊆(attachments G T.vertices z).map K := by
    intro j hj
    obtain ⟨mem,large⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    have large : len m < j.val := of_decide_eq_true large
    let idx : Fin (clique m) := ⟨j.val-(len m+1),by have := j.isLt;change j.val<len m+1+clique m at this;omega⟩
    have eq : crown idx=j := Fin.ext (by change len m+1+(j.val-(len m+1))=j.val;omega)
    refine Finset.mem_map.mpr ⟨cliqueMap h idx,?_,?_⟩
    · have adj := (contact_iff G (embedding h) z j).mp (member h sub mem)
      rw [←eq] at adj
      change G.adj z (put h (crown idx))=true at adj
      rw [imagesCrown] at adj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩
    change crown ((cliqueMap h).symm (cliqueMap h idx))=j
    rw [Equiv.symm_apply_apply,eq]
  have ndup : right.Nodup := ((support_subset h sub).nodup (List.nodup_finRange _)).filter _
  have room := Finset.card_le_card reduced
  rw [List.toFinset_card_of_nodup ndup,Finset.card_map] at room
  have thresholdEq : C13SmallCliqueMarkedBlocks.threshold T.a=12-clique m := by
    unfold C13SmallCliqueMarkedBlocks.threshold C13SmallCliqueMarkedBlocks.base
    rw [h.clique]
    unfold C13SmallCliqueMarkedBlocks.clique
    have := T.a.isLt
    omega
  have old : admissible m S=true := by
    unfold admissible
    apply Bool.and_eq_true_iff.mpr
    have room' : right.length≤(attachments G T.vertices z).card := room
    have upper : right.length < clique m := by
      change (attachments G T.vertices z).card≤C13SmallCliqueMarkedBlocks.clique T.a-1 at kBound
      have positive : 0<clique m := (by decide +kernel : ∀ m : Fin 4,0<clique m) m
      have sizes := h.clique
      exact (room'.trans kBound).trans_lt (by omega)
    refine ⟨decide_eq_true upper,?_⟩
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_ne_true
    intro both
    obtain ⟨iFit,jFit,close,clash⟩ := of_decide_eq_true both
    have bound := separated T.route awayK awayP (slot i hi iFit) (slot j hj jFit) (by omega)
    change T.route.length+3-C13SmallCliqueMarkedBlocks.threshold T.a≤j.val-i.val at bound
    rw [←h.length,thresholdEq] at bound
    have pFit : len m+2≥12-clique m := (by decide +kernel : ∀ m : Fin 4,len m+2≥12-clique m) m
    omega
  
  have sides : lineBound m S=true := by
    unfold lineBound
    change (if 2≤right.length then S.all _ else true)=true
    split
    · rename_i double
      apply List.all_eq_true.mpr
      intro j hj
      apply decide_eq_true
      by_cases over : len m<j.val
      · exact Or.inl over
      apply Or.inr
      have mark : z∈C13SmallCliquePhysicalCut.marked T :=
        Finset.mem_filter.mpr ⟨out,double.trans room⟩
      obtain ⟨i,ei,adj⟩ := (witnessed T.route z _).mp (slot j hj (by omega))
      obtain ⟨l,lne,lc⟩ :=
        (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.anchors)
          T mark T.route.route.a
      obtain ⟨r,rne,rc⟩ :=
        (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.anchors)
          T mark T.route.route.b
      have hl := ((earOld% C13SmallCliqueRowBounds Erdos556External.C13SmallCliqueRowBounds.sides)
        T out adj lc).1 lne
      have hr := ((earOld% C13SmallCliqueRowBounds Erdos556External.C13SmallCliqueRowBounds.sides)
        T out adj rc).2 rne
      have actual := h.length
      exact ⟨by omega,by omega⟩
    rfl
  have noLoop : noSingle m S=true := by
    unfold noSingle
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_ne_true
    intro found
    obtain ⟨a,ha,first⟩ := List.any_eq_true.mp found
    obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp first
    let point : On (relation G) 0 z z (↑(exterior T) : Set (Fin n)) :=
      ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>out⟩
    exact conflictOn h point (by decide) (by decide) (by decide) avoid (member h sub ha) (member h sub hb) hit
  unfold C13Order44CrownModel.row
  simp [old,sides,noLoop]

theorem row_le {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    {z : Fin n} (out : z∈exterior T) (avoid : ¬G.ContainsCycle 13) :
    (support h z).length≤C13Order44CrownModel.cap m := by
  by_contra! more
  let k := C13Order44CrownModel.cap m+1
  let S := (support h z).take k
  have sub : S.Sublist (support h z) := List.take_sublist _ _
  have size : S.length=k := by simpa [S,k] using more
  exact C13Order44CrownModel.row_bound m S (support_subset h sub) size (permitted h out sub avoid)

theorem no_exterior_path {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    {x y : Fin n} {ell k l s : Nat} (window : C13Order44CrownModel.Window m ell k l)
    (hx : x∈exterior T) (hy : y∈exterior T) (avoid : ¬G.ContainsCycle 13)
    (degX : k≤(support h x).length) (degY : l≤(support h y).length)
    (segment : On (relation G) s x y (↑(exterior T) : Set (Fin n))) (size : ell+s+2=13) : False := by
  let A := (support h x).take k
  let B := (support h y).take l
  have aSub : A.Sublist (support h x) := List.take_sublist _ _
  have bSub : B.Sublist (support h y) := List.take_sublist _ _
  obtain ⟨a,ha,b,hb,hit⟩ := C13Order44CrownModel.adjacent window A B
    (support_subset h aSub) (support_subset h bSub)
    (by simp [A,degX]) (by simp [B,degY]) (permitted h hx aSub avoid) (permitted h hy bSub avoid)
  have limits : 6≤ell ∧ ell≤11 := by cases window <;> decide
  exact conflictOn h segment limits.1 limits.2 size avoid (member h aSub ha) (member h bSub hb) hit

#print axioms row_le
#print axioms no_exterior_path
end Erdos556External.C13Order44CrownPaid
