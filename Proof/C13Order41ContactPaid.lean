module
import all C13Order41ContactEmbedding

/-! Christian Hissibini, private. Debit contacts by closing the forbidden
cycle through one exterior vertex or one actual exterior edge. -/
namespace Erdos556External.C13Order41ContactPaid

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row by_image)
open C13SmallCliqueEarGeometry (slots witnessed separated)
open C12ShortCircumference (relation)
open C13Order49AnchorWindows (contacts contact_iff)
open C13Order41ContactModel (V len clique width graph admissible)
open C13Order41ContactEmbedding (ModeOf embedding put range_embedding line crown imagesLine imagesCrown cliqueMap)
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

private theorem permitted {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    {z : Fin n} (out : z∈exterior T) {S : List (V m)} (sub : S.Sublist (support h z)) :
    admissible m S=true := by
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
  have thresholdEq : C13SmallCliqueMarkedBlocks.threshold T.a=12-clique m := by
    unfold C13SmallCliqueMarkedBlocks.threshold C13SmallCliqueMarkedBlocks.base
    rw [h.clique]
    unfold C13SmallCliqueMarkedBlocks.clique
    have := T.a.isLt
    omega
  change T.route.length+3-C13SmallCliqueMarkedBlocks.threshold T.a≤j.val-i.val at bound
  rw [←h.length,thresholdEq] at bound
  have pFit : len m+2≥12-clique m := (by decide +kernel : ∀ m : Fin 4,len m+2≥12-clique m) m
  omega

theorem small_row {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    (nonzero : m≠0) {z : Fin n} (out : z∈exterior T) (avoid : ¬G.ContainsCycle 13) :
    (support h z).length<C13Order41ContactModel.crown m := by
  by_contra! large
  let k := C13Order41ContactModel.crown m
  let S := (support h z).take k
  have sub : S.Sublist (support h z) := List.take_sublist _ _
  have size : S.length=k := by simpa [S] using large
  obtain ⟨a,ha,b,hb,hit⟩ := C13Order41ContactModel.single m nonzero S
    (support_subset h sub) size (permitted h out sub)
  let F : Fin 1 ↪ Fin n := ⟨fun _=>z,fun i j _=>Fin.eq_zero i|>.trans (Fin.eq_zero j).symm⟩
  have separate : Disjoint (Set.range (embedding h)) (Set.range F) := Set.disjoint_left.mpr
    (fun x yes no=>by obtain ⟨_,rfl⟩ := no;exact fresh h out yes)
  let walk : Path (relation (G.induced F F.injective)).Adj 1 :=
    ⟨id,fun _ _ e=>e,fun i=>Fin.elim0 i⟩
  exact C13Order49AnchorWindows.conflict G (graph m) (embedding h) F separate
    (C13Order41ContactEmbedding.edges h) walk 0 0 (by decide) (by decide) avoid
    (member h sub ha) (member h sub hb) hit

theorem independent_full {n : Nat} {G : Graph n} {T : Triangular G} (h : ModeOf T 0)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (xLarge : 6≤(support h x).length) (yLarge : 6≤(support h y).length)
    (avoid : ¬G.ContainsCycle 13) : ¬(relation G).Adj x y := by
  intro adj
  have ne : x≠y := fun eq=> (relation G).loopless y (eq ▸ adj)
  let S := (support h x).take 6
  let W := (support h y).take 6
  have s : S.Sublist (support h x) := List.take_sublist _ _
  have w : W.Sublist (support h y) := List.take_sublist _ _
  obtain ⟨a,ha,b,hb,hit⟩ := C13Order41ContactModel.pair S W (support_subset h s) (support_subset h w)
    (by simp [S,Nat.min_eq_left xLarge]) (by simp [W,Nat.min_eq_left yLarge]) (permitted h hx s) (permitted h hy w)
  let F : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have separate : Disjoint (Set.range (embedding h)) (Set.range F) := Set.disjoint_left.mpr (by
    rintro _ here ⟨i,rfl⟩
    fin_cases i
    · exact fresh h hx here
    exact fresh h hy here)
  let walk : Path (relation (G.induced F F.injective)).Adj 2 :=
    ⟨id,fun _ _ e=>e,fun i=>by fin_cases i;exact adj⟩
  exact C13Order49AnchorWindows.conflict G (graph 0) (embedding h) F separate
    (C13Order41ContactEmbedding.edges h) walk 0 1 (by decide) (by decide) avoid
    (member h s ha) (member h w hb) hit

#print axioms small_row
#print axioms independent_full
end Erdos556External.C13Order41ContactPaid

