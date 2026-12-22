module
public meta import Lean.PrivateName
import all C13Order49OneCutReduction

/-! Christian Hissibini, private. Reuse the verified one-edge windows
on two disjoint pairs of the four terminal pentagons. -/
namespace Erdos556External.C13Order49PairWindowSchedule
open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open Erdos556.OddWindows (Path)
open C13Order47AttachmentSums (charge)
open C13Order49AnchorWindows (contacts contact_iff)
open C13Order49SingleCutWindows (core attachment_windows)
open C12SpokeNormalization (shifted)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

macro "oneCut49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49OneCutReduction name.getId))
macro "oneWindow49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49SingleCutWindows name.getId))

private abbrev Window := Nat × (List Nat × Nat)
private def four := ([0,1,8,9],10)
private def left := ([0,1,9],8)
private def right := ([0,8,9],8)

private def schedule (q : Nat) : List Window :=
  if 26≤q then [(0,four),(2,left),(4,left),(6,left),(10,right),(12,right),(14,right),(16,four)]
  else if 18≤q then [(0,left),(2,four),(4,four),(6,four),(8,right)]
  else ((List.range 4).filter (fun j=>2*j+9<q)).map (fun j=>(2*j,four))

private def points (w : Window) : List Nat := w.2.1.map (w.1+·)
private def weight (w : Window) : Nat := 4*w.2.1.length-w.2.2
def credit (q : Nat) : Nat := ((schedule q).map weight).sum

private theorem verified : ∀ q : Fin 30,(schedule q.val |>.flatMap points).Nodup ∧
    ∀ w∈schedule q.val,w.1+9<q.val ∧ w.2.2≤4*w.2.1.length ∧
      w.2∈(oneWindow49% Erdos556External.C13Order49SingleCutWindows.pack) := by decide +kernel

private def interval {m q : Nat} {H : Graph m} (W : Path (relation H).Adj q)
    (start : Nat) (fits : start+9<q) : Path (relation H).Adj 10 := by
  let pos (i : Fin 10) : Fin q := ⟨start+i.val,by have := i.isLt;omega⟩
  refine ⟨W.vertex ∘ pos,W.injective.comp ?_,?_⟩
  · intro i j eq
    have h := congrArg (fun i : Fin q=>i.val) eq
    apply Fin.ext
    change start+i.val=start+j.val at h
    omega
  intro i
  let j : Fin (q-1) := ⟨start+i.val,by have := i.isLt;omega⟩
  have h := W.step j
  change (relation H).Adj (W.vertex ⟨start+i.val,by have := i.isLt;omega⟩)
    (W.vertex ⟨start+(i.val+1),by have := i.isLt;omega⟩)
  have next : (⟨start+(i.val+1),by have := i.isLt;omega⟩ : Fin q)=
      ⟨j.val+1,by have := j.isLt;omega⟩ := Fin.ext (by dsimp [j];omega)
  rw [next]
  exact h

private theorem physical {n m q : Nat} (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (apart : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {i j},core.Adj i j → (relation G).Adj (A i) (A j))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q) (small : q≤29)
    (cap : ∀ x,(contacts G A (F x)).card≤4) :
    credit q+(∑ x : Fin m,(contacts G A (F x)).card)≤4*m := by
  classical
  let bill (x : Fin m) := (contacts G A (F x)).card
  let loss (x : Fin m) := 4-bill x
  let index (i : Nat) := walk.vertex ⟨i%q,Nat.mod_lt _ positive⟩
  let pack := schedule q
  let occupied := pack.flatMap points
  obtain ⟨once,legal⟩ := verified ⟨q,by omega⟩
  have inner (w : Window) (hw : w∈pack) : ∀ i∈w.2.1,i<10 := by
    have all : ∀ w∈(oneWindow49% Erdos556External.C13Order49SingleCutWindows.pack),
        ∀ i∈w.1,i<10 := by decide +kernel
    exact all _ (legal w hw).2.2
  have inside (i : Nat) (hi : i∈occupied) : i<q := by
    obtain ⟨w,hw,here⟩ := List.mem_flatMap.mp hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp here
    have fit : w.1+9<q := (legal w hw).1
    have jSmall := inner w hw j hj
    omega
  have distinct : (occupied.map index).Nodup := List.Nodup.map_on (fun i hi j hj eq=>by
    have e := congrArg (fun z : Fin q=>z.val) (walk.injective eq)
    change i%q=j%q at e
    rwa [Nat.mod_eq_of_lt (inside i hi),Nat.mod_eq_of_lt (inside j hj)] at e) once
  have row (x : Fin m) :
      ((List.finRange 10).filter (fun a=>G.adj (F x) (A a))).length=bill x := by
    let L := (List.finRange 10).filter (fun a=>G.adj (F x) (A a))
    have exact : L.toFinset=contacts G A (F x) := by
      ext a
      simp only [L,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,contact_iff]
      rfl
    have once : L.Nodup := (List.nodup_finRange _).filter _
    exact (List.toFinset_card_of_nodup once).symm.trans (congrArg Finset.card exact)
  have debit (w : Window) (hw : w∈pack) : weight w≤((points w).map (loss ∘ index)).sum := by
    obtain ⟨fit,save,valid⟩ := legal w hw
    change w.1+9<q at fit
    let sub := interval walk w.1 fit
    have upper := attachment_windows G A F apart @embed short avoid sub w.2.1 w.2.2 valid
    change ((w.2.1.map (fun i=>((List.finRange 10).filter
      (fun a=>G.adj (F (sub.vertex ⟨i%10,Nat.mod_lt _ (by decide)⟩)) (A a))).length)).sum)≤_ at upper
    simp only [row] at upper
    have same : (w.2.1.map (fun i=>bill (sub.vertex ⟨i%10,Nat.mod_lt _ (by decide)⟩))) =
        (w.2.1.map (fun i=>bill (index (w.1+i)))) := by
      apply List.map_congr_left
      intro i hi
      have stop := inner w hw i hi
      have bound : w.1+i<q := by omega
      simp only [index,sub,interval,Function.comp_apply,Nat.mod_eq_of_lt stop,Nat.mod_eq_of_lt bound]
    rw [same] at upper
    have total (L : List Nat) :
        (L.map (fun i=>loss (index (w.1+i)))).sum+(L.map (fun i=>bill (index (w.1+i)))).sum=4*L.length := by
      induction L with
      | nil => simp
      | cons j rest ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
        have atPoint : loss (index (w.1+j))+bill (index (w.1+j))=4 := Nat.sub_add_cancel (cap _)
        omega
    have sameTotal := total w.2.1
    change 4*w.2.1.length-w.2.2≤((w.2.1.map (w.1+·)).map (loss ∘ index)).sum
    rw [List.map_map]
    exact (by simpa [Function.comp_def] using (show 4*w.2.1.length-w.2.2≤
      (w.2.1.map (fun i=>loss (index (w.1+i)))).sum by omega))
  have sum : credit q≤((occupied.map index).map loss).sum := by
    change (pack.map weight).sum≤((pack.flatMap points).map index |>.map loss).sum
    rw [List.map_map]
    have add (L : List Window) (all : ∀ w∈L,weight w≤((points w).map (loss ∘ index)).sum) :
        (L.map weight).sum≤((L.flatMap points).map (loss ∘ index)).sum := by
      induction L with
      | nil => simp
      | cons w rest ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
        exact Nat.add_le_add (all w (List.mem_cons_self ..)) (ih (fun v hv=>all v (List.mem_cons_of_mem _ hv)))
    exact add pack debit
  rw [←List.sum_toFinset _ distinct] at sum
  have paid := sum.trans (Finset.sum_le_sum_of_subset (f:=loss) (Finset.subset_univ (occupied.map index).toFinset))
  have exact : (∑ x : Fin m,loss x)+(∑ x : Fin m,bill x)=4*m := by
    rw [←Finset.sum_add_distrib]
    simp_rw [(show ∀ x : Fin m,loss x+bill x=4 from fun x=>Nat.sub_add_cancel (cap x))]
    simp [Nat.mul_comm]
  change credit q+(∑ x : Fin m,bill x)≤4*m
  omega

theorem pair {n m q : Nat} (G : Graph n) (X Y : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range X.vertices) (Set.range Y.vertices))
    (cleanX : Disjoint (Set.range X.vertices) (Set.range F))
    (cleanY : Disjoint (Set.range Y.vertices) (Set.range F))
    (bridge : 0<C13RimCutContacts.count X Y)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q) (small : q≤29) :
    credit q+(∑ x : Fin m,(charge X F x+charge Y F x))≤4*m := by
  obtain ⟨i,j,edge⟩ := C13Order48TwoConnectedRims.aBridge G X Y bridge
  let R := shifted X i
  let S := shifted Y j
  have rRange := (oneCut49% Erdos556External.C13Order49OneCutReduction.shift_range) X i
  have sRange := (oneCut49% Erdos556External.C13Order49OneCutReduction.shift_range) Y j
  have apart' : Disjoint (Set.range R.vertices) (Set.range S.vertices) := by
    change Disjoint (Set.range (shifted X i).vertices) (Set.range (shifted Y j).vertices)
    rwa [rRange,sRange]
  have rClean : Disjoint (Set.range R.vertices) (Set.range F) := by
    change Disjoint (Set.range (shifted X i).vertices) (Set.range F)
    rwa [rRange]
  have sClean : Disjoint (Set.range S.vertices) (Set.range F) := by
    change Disjoint (Set.range (shifted Y j).vertices) (Set.range F)
    rwa [sRange]
  let A := (oneCut49% Erdos556External.C13Order49OneCutReduction.motif) R S apart'
  have separate : Disjoint (Set.range A) (Set.range F) := by
    unfold A
    rw [(oneCut49% Erdos556External.C13Order49OneCutReduction.image_motif)]
    exact Set.disjoint_union_left.mpr ⟨rClean,sClean⟩
  have zero : ∀ a : Fin 5,RamseyC9.cycleStep a 0=a := by decide +kernel
  have join : (relation G).Adj (R.vertices 0) (S.vertices 0) := by
    simpa [R,S,shifted,C12SpokeNormalization.idx,zero] using edge
  have mapped : ∀ {a b},core.Adj a b → (relation G).Adj (A a) (A b) :=
    fun h=>(oneCut49% Erdos556External.C13Order49OneCutReduction.motif_edges) G R S apart' join h
  have tally (x : Fin m) : (contacts G A (F x)).card=charge R F x+charge S F x :=
    (oneCut49% Erdos556External.C13Order49OneCutReduction.motif_charge) G R S F apart' x
  have upper (x : Fin m) : (contacts G A (F x)).card≤4 := by
    rw [tally]
    exact Nat.add_le_add (C13Order47AttachmentSums.cap G R F short rClean x)
      (C13Order47AttachmentSums.cap G S F short sClean x)
  have bound := physical G A F separate mapped short avoid walk positive small upper
  simp only [tally] at bound
  change credit q+(∑ x : Fin m,((touches R (F x)).card+(touches S (F x)).card))≤4*m at bound
  simpa [R,S,charge,(oneCut49% Erdos556External.C13Order49OneCutReduction.shift_contacts)] using bound

#print axioms pair
end Erdos556External.C13Order49PairWindowSchedule

