module
import all C13Order45TuranReturn
import all Erdos556External.KopylovOdd

/-! A short-circumference block of order 26 to 29 in the exterior of
the second triangle uses the four-clique restriction at its peeled tail. -/
namespace Erdos556External.C13Order47TriangleElevenKopylov

open RamseyC9
open C12ShortCircumference (relation edge_count)
open C13ColourBlockFrontier (booleanView relation_view)
open Erdos556External.ThresholdSaturation Erdos556External.KopylovCore
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem nonemptyNumbers : ∀ n r : Fin 30,26≤n.val → 10≤r.val → r.val≤15 →
    Nat.choose r.val 2+(17-r.val)*(n.val-r.val)≤7*n.val-11 := by decide +kernel

private theorem viewCount {n : Nat} (G : Graph n) (xs : List (Fin n)) :
    (booleanView G).edgeCountIn xs=G.edgeCountIn xs := by
  induction xs with
  | nil => rfl
  | cons x ys ih =>
    change (booleanView G).degreeIn ys x+(booleanView G).edgeCountIn ys=
      G.degreeIn ys x+G.edgeCountIn ys
    have eq : (booleanView G).degreeIn ys x=G.degreeIn ys x := rfl
    rw [eq,ih]

private theorem tail {n : Nat} (G : Graph n)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j))
    (xs : List (Fin n)) (once : xs.Nodup) (size : xs.length=8) : G.edgeCountIn xs≤21 := by
  classical
  let F := booleanView G
  let S := xs.toFinset
  have noClique : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j→F.adj (f i) (f j)=true := by
    rintro ⟨f,edges⟩
    apply noFour
    refine ⟨f,?_⟩
    intro i j diff
    have known : (relation F).Adj (f i) (f j) := edges i j diff
    rwa [show relation F=G from relation_view G] at known
  have cnt := C13Order45TuranReturn.inducedCap F S noClique
  have eS : S.card=8 := (List.toFinset_card_of_nodup once).trans size
  rw [eS,show SimpleGraph.turanNumber 8 3=21 by decide +kernel] at cnt
  have perm : S.toList.Perm xs := (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) once).mpr (by simp [S])
  rw [F.edgeCountIn_perm perm] at cnt
  exact (viewCount G xs) ▸ cnt

theorem paid {n : Nat} (G : Graph n) (low : 26≤n) (high : n≤29)
    (two : G.IsTwoConnected) (short : ¬G.HasCycleAtLeast 17)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j)) :
    G.edgeCount≤7*n-11 := by
  classical
  obtain ⟨H,sub,mono,twoH,shortH,sat⟩ := exists_two_connected_saturated_extension G (by decide) two short
  obtain ⟨C⟩ := H.exists_degreeCore 8 (List.finRange n) (List.nodup_finRange n)
  by_cases empty : C.vertices=[]
  · have smallDegree (xs : List (Fin n)) (nodup : xs.Nodup) (many : 8<xs.length) :
        ∃ x∈xs,G.degreeIn xs x≤8 := by
      by_contra! large
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (by rintro rfl;simp at many)
      have monotone (y : Fin n) : G.degreeIn xs y≤H.degreeIn xs y := by
        unfold Graph.degreeIn
        apply List.countP_mono_left
        intro z _ hz
        exact decide_eq_true (sub y z (of_decide_eq_true hz))
      have minimum (y : Fin n) (hy : y∈xs) : 8<H.degreeIn xs y := (large y hy).trans_le (monotone y)
      have keep := C.keeps xs nodup (fun x _=>List.mem_finRange x) minimum hx
      rw [empty] at keep
      exact List.not_mem_nil keep
    have peel : ∀ len : Nat,∀ xs : List (Fin n),xs.length=len → xs.Nodup → 8≤len →
        G.edgeCountIn xs≤21+8*(len-8) := by
      intro len
      induction len using Nat.strongRecOn with
      | ind len ih =>
        intro xs size nodup room
        by_cases endAt : len=8
        · simpa [endAt] using tail G noFour xs nodup (size.trans endAt)
        have step : 8<xs.length := by omega
        obtain ⟨x,hx,dx⟩ := smallDegree xs nodup step
        have restSize : (xs.erase x).length+1=len := by rw [List.length_erase_of_mem hx,size];omega
        have perm := List.perm_cons_erase hx
        have count := G.edgeCountIn_perm perm
        change G.edgeCountIn xs=G.degreeIn (xs.erase x) x+G.edgeCountIn (xs.erase x) at count
        have upper := G.degreeIn_le_of_subset (nodup.erase x) (fun _ h=>List.erase_subset h) x
        have lower := ih (xs.erase x).length (by omega) (xs.erase x) rfl (nodup.erase x) (by omega)
        omega
    have total := peel n (List.finRange n) List.length_finRange (List.nodup_finRange n) (by omega)
    rw [Graph.edgeCountIn_finRange] at total
    omega
  · obtain ⟨r,lo,hi,cap⟩ := nonempty_core_budget H (m:=8) (by decide) (by omega) twoH sat shortH C empty
    exact (mono.trans cap).trans (nonemptyNumbers ⟨n,by omega⟩ ⟨r,by omega⟩ low lo hi)

#print axioms paid
end Erdos556External.C13Order47TriangleElevenKopylov
