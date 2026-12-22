module
import all C13Order49DistanceSeven0
import all C13Order49DistanceSeven1
import all C13Order49DistanceSeven2
import all C13Order49DistanceSeven3

/-! Twelve disjoint pairs at distance seven on a 26-vertex path.
Every three-edge motif forces at most four contacts per pair. -/
namespace Erdos556External.C13Order49SevenGap26

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open Erdos556.OddWindows (Path)
open C12ShortCircumference (relation)
open C13Order49ThreeEdgeWindows (core active compatible rows cap sound)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def windows : List (List Nat × Nat) := [([0,7],4),([1,8],4),([2,9],4),([3,10],4),([4,11],4),([5,12],4),([6,13],4),([14,21],4),([15,22],4),([16,23],4),([17,24],4),([18,25],4)]

private theorem bounded (k : Fin 4) (xs : List (C13Order49WindowSearch.Signature 10))
    (valid : C13Order49WindowSearch.admitted (compatible k) (rows k [0,7]) xs) :
    (xs.map List.length).sum≤4 := by
  have choose {a : C13Order49WindowSearch.Signature 10}
      (rest : List (C13Order49WindowSearch.Signature 10))
      (h : C13Order49WindowSearch.admitted (compatible k) (rows k [0,7]) (a::rest)) :
      a∈C13Order49ThreeEdgeWindows.signatures k ∧
      C13Order49WindowSearch.admitted (compatible k)
        [(7,(C13Order49ThreeEdgeWindows.signatures k).filter (compatible k 7 a))] rest := by
    rw [rows,List.map_cons,List.map_cons,List.map_nil,C13Order49WindowSearch.admitted] at h
    change _ ∧ C13Order49WindowSearch.admitted (compatible k)
      [(7,(C13Order49ThreeEdgeWindows.signatures k).filter (compatible k 7 a))] rest at h
    exact h
  rcases xs with _|⟨a,_|⟨b,_|⟨extra,tail⟩⟩⟩
  · simp
  · have no := (choose [] valid).2
    simp [C13Order49WindowSearch.admitted] at no
  · obtain ⟨ha,hb⟩ := choose [b] valid
    rw [C13Order49WindowSearch.admitted] at hb
    obtain ⟨inDomain,_⟩ := hb
    obtain ⟨member,compatibleB⟩ := List.mem_filter.mp inDomain
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    fin_cases k
    · exact C13Order49DistanceSeven0.pair _ _ ha member compatibleB
    · exact C13Order49DistanceSeven1.pair _ _ ha member compatibleB
    · exact C13Order49DistanceSeven2.pair _ _ ha member compatibleB
    exact C13Order49DistanceSeven3.pair _ _ ha member compatibleB
  · have no := (choose (b::extra::tail) valid).2
    rw [C13Order49WindowSearch.admitted] at no
    change _ ∧ C13Order49WindowSearch.admitted (compatible k) [] (extra::tail) at no
    have impossible := no.2
    simp [C13Order49WindowSearch.admitted] at impossible

private theorem valid :
    (windows.flatMap Prod.fst).Nodup ∧
    ∀ w∈windows,(∀ i∈w.1,i<26) ∧ w.1.Pairwise (·<·) ∧ w.2≤4*w.1.length := by
  decide +kernel

private theorem offsets (w : List Nat × Nat) (hw : w∈windows) :
    w.1.map (·-w.1.headD 0)=[0,7] := by
  have checked : windows.all (fun w=>decide (w.1.map (·-w.1.headD 0)=[0,7]))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked w hw)

private theorem sizes (w : List Nat × Nat) (hw : w∈windows) :
    w.2=4 ∧ w.1.length=2 := by
  have checked : windows.all (fun w=>decide (w.2=4 ∧ w.1.length=2))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked w hw)

theorem pays {n m : Nat} (mode : Fin 4) (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},(core mode).Adj a b → (relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 26)
    (bill : ∀ x : Fin m, ((List.finRange 10).filter
      (fun a => active mode a && G.adj (F x) (A a))).length ≤ cap mode) :
    48 + (∑ x : Fin m, ((List.finRange 10).filter
      (fun a => active mode a && G.adj (F x) (A a))).length) ≤ cap mode*m := by
  classical
  let charge (x : Fin m) := ((List.finRange 10).filter
    (fun a => active mode a && G.adj (F x) (A a))).length
  let loss (x : Fin m) := cap mode-charge x
  let index (i : Nat) := walk.vertex ⟨i%26,Nat.mod_lt _ (by decide)⟩
  let pack := windows
  let occupied := pack.flatMap Prod.fst
  have distinct : occupied.Nodup := valid.1
  have small (i : Nat) (hi : i∈occupied) : i<26 := by
    obtain ⟨w,hw,hi⟩ := List.mem_flatMap.mp hi
    exact (valid.2 w hw).1 i hi
  have different : (occupied.map index).Nodup := List.Nodup.map_on (fun i hi j hj eq => by
    have same := congrArg Fin.val (walk.injective eq)
    change i%26=j%26 at same
    rwa [Nat.mod_eq_of_lt (small i hi),Nat.mod_eq_of_lt (small j hj)] at same) distinct
  have debit (w : List Nat × Nat) (hw : w∈pack) : w.2≤(w.1.map (loss ∘ index)).sum := by
    obtain ⟨fit,order,saving⟩ := valid.2 w hw
    let label (i : Nat) := (List.finRange 10).filter (fun a => active mode a && G.adj (F (index i)) (A a))
    have eq (i : Nat) (hi : i∈w.1) : index i=walk.vertex ⟨i,fit i hi⟩ :=
      congrArg walk.vertex (Fin.ext (Nat.mod_eq_of_lt (fit i hi)))
    have base (i : Nat) (hi : i∈w.1) : w.1.headD 0 ≤ i := by
      cases hs : w.1 with
      | nil => simp [hs] at hi
      | cons first rest =>
        rw [hs] at hi order
        simp only [List.headD_cons]
        rcases List.mem_cons.mp hi with rfl|ht
        · exact le_rfl
        exact ((List.pairwise_cons.mp order).1 i ht).le
    have permit := sound mode G A F separate @embed short avoid walk w.1 fit order (w.1.headD 0)
      base label (fun i hi=>by simp only [label,eq i hi])
    have normalized : w.1.map (·-w.1.headD 0)=[0,7] := offsets w hw
    rw [normalized] at permit
    have upper := bounded mode _ permit
    have count : ((w.1.map (loss ∘ index)).sum)+((w.1.map (charge ∘ index)).sum) =
        cap mode*w.1.length := by
      induction w.1 with
      | nil => simp
      | cons i tail ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Function.comp_apply,Nat.mul_succ]
        have point : loss (index i)+charge (index i)=cap mode := Nat.sub_add_cancel (bill _)
        omega
    have score : w.2=4 ∧ w.1.length=2 := sizes w hw
    change ((w.1.map label).map List.length).sum≤_ at upper
    rw [List.map_map] at upper
    change (w.1.map (charge ∘ index)).sum≤_ at upper
    rw [score.2] at count
    change _+_=8 at count
    omega
  have covered : 48≤((occupied.map index).map loss).sum := by
    have total : (pack.map Prod.snd).sum=48 := by decide
    rw [←total]
    change (pack.map Prod.snd).sum≤((pack.flatMap Prod.fst).map index |>.map loss).sum
    rw [List.map_map]
    have add (p : List (List Nat × Nat)) (each : ∀ w∈p,w.2≤(w.1.map (loss ∘ index)).sum) :
        (p.map Prod.snd).sum≤((p.flatMap Prod.fst).map (loss ∘ index)).sum := by
      induction p with
      | nil => simp
      | cons w rest ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
        exact Nat.add_le_add (each w (List.mem_cons_self ..))
          (ih (fun v hv => each v (List.mem_cons_of_mem _ hv)))
    exact add pack debit
  rw [←List.sum_toFinset _ different] at covered
  have total := covered.trans (Finset.sum_le_sum_of_subset (f:=loss)
    (Finset.subset_univ (occupied.map index).toFinset))
  have exact : (∑ x : Fin m,loss x)+(∑ x : Fin m,charge x)=cap mode*m := by
    rw [←Finset.sum_add_distrib]
    simp_rw [(show ∀ x : Fin m,loss x+charge x=cap mode from fun x=>Nat.sub_add_cancel (bill x))]
    simp [Nat.mul_comm]
  change 48+(∑ x : Fin m,charge x)≤_
  omega

#print axioms pays
end Erdos556External.C13Order49SevenGap26
