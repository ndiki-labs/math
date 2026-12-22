module
import all SmallStableClosure

namespace Erdos556External.SmallStableCap
open Erdos556 CommonNeighbourPools DistinctRepresentatives
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

private theorem improve {N m : Nat} (seven : 7≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aSize : A.length=2*m-4) (bSize : B.length=2*m)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cut : ∀ x∈A,∀ y∈B,colour x y=green)
    (w : Fin N) (wA : w∉A) (wB : w∉B)
    (colA : ∀ x∈A,colour w x=blue ∨ colour w x=green)
    (colB : ∀ x∈B,colour w x=blue ∨ colour w x=green)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : MonochromaticCycle (2*m+1) colour := by
  let E:=neighbours B colour blue w
  have blueBound : E.length≤1 := by
    by_contra excess
    have hit := CliqueInsertion.insert_cycle (t:=1) (by omega) B bND (by omega)
      (fun _=>w) (fun x y _=>Subsingleton.elim x y)
      (fun _ x hx eq=>wB (eq.symm ▸ hx)) colour symmetric blue bClique
      (fun _=>show 2*1≤E.length by omega)
    rw [bSize] at hit
    exact cycleFree hit
  let T:=available B E
  have count : B.length≤T.length+E.length:=available_budget B E bND
  have kept : T⊆B := fun x hx=>((mem_available x B E).mp hx).1
  have nd : T.Nodup := bND.filter _
  have high := nd.length_le_of_subset kept
  have contact (x) (hx : x∈T) : colour w x=green := by
    apply (colB _ (kept hx)).resolve_left
    intro blueAt
    exact ((mem_available x B E).mp hx).2 (by simp [E,neighbours,kept hx,blueAt])
  have absent : ∀ x∈A,colour w x≠green := by
    rcases CliqueKernelPaths.no_green_side (by omega : 2≤m) colour symmetric green A B aND bND
      (by omega) (by omega) apart cut cycleFree w wA wB with free|bad
    · exact free
    obtain ⟨x,hx,_⟩:=ThreeTransitions.chooseFresh T [] nd (by simp;omega)
    exact (bad _ (kept hx) (contact x hx)).elim
  have blueAt (x) (hx : x∈A) : colour w x=blue := (colA x hx).resolve_right (absent x hx)
  have joined : (w::A).Nodup := List.nodup_cons.mpr ⟨wA,aND⟩
  have diff : ∀ x∈w::A,∀ y∈T,x≠y := by
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|inside
    · exact fun eq=>wB (eq.symm ▸ kept hy)
    exact apart x inside _ (kept hy)
  have extended : ∀ x∈w::A,∀ y∈w::A,x≠y → colour x y=blue := by
    intro x hx y hy ne
    rcases List.mem_cons.mp hx with rfl|xin
    · exact blueAt y ((List.mem_cons.mp hy).resolve_left ne.symm)
    rcases List.mem_cons.mp hy with rfl|yin
    · exact (symmetric _ _).trans (blueAt x xin)
    exact aClique x xin y yin ne
  refine SmallStableClosure.cycle_of_actual_two_cliques seven many colour symmetric red green blue
    rg rb gb (w::A) T joined nd diff (by simp;omega) (by simp;omega) (by omega) (by omega)
    extended (fun x hx y hy=>bClique x (kept hx) y (kept hy)) ?_
  intro x hx y hy
  rcases List.mem_cons.mp hx with rfl|inside
  · exact contact y hy
  exact cut x inside y (kept hy)

theorem cycle_from_stable_list {N m : Nat} (seven : 7≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (host : List (Fin N)) (distinct : host.Nodup) (size : host.length=4*m-3)
    (noRed : ∀ x∈host,∀ y∈host,x≠y → colour x y≠red) : MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  have palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=green ∨ colour x y=blue := by
    intro x hx y hy different
    exact (CliqueKernelClosure.colour_palette red green blue (colour x y) rg rb gb).resolve_left (noRed x hx y hy different)
  have closePartition (c d : Fin 3) (rc : red≠c) (rd : red≠d) (cd : c≠d)
      (P : OddTwoColourStability.Partition m colour c d host) : MonochromaticCycle (2*m+1) colour := by
    have coreND := (List.nodup_append.mp P.distinct).1
    have data := List.nodup_append.mp coreND
    have order := P.order
    have omitted := P.fewOmitted
    have leftUpper := P.leftUpper
    have rightUpper := P.rightUpper
    have leftLower : 2*m-4≤P.left.length := by omega
    have rightLower : 2*m-4≤P.right.length := by omega
    have fallback (sizeO : P.omitted.length=1) :
        ∃ w, w∉P.left ∧ w∉P.right ∧
        (∀ x∈P.left,colour w x=c ∨ colour w x=d) ∧
        (∀ y∈P.right,colour w y=c ∨ colour w y=d) := by
      let w:=P.omitted[0]'(by omega)
      have mem : w∈P.omitted:=List.getElem_mem _
      have off (x) (h : x∈P.left++P.right) : w≠x :=
        ((List.nodup_append.mp P.distinct).2.2 _ h _ mem).symm
      have here : w∈host := (P.covers w).mpr (List.mem_append_right _ mem)
      have col (x) (h : x∈P.left++P.right) : colour w x=c ∨ colour w x=d := by
        have hostX := (P.covers x).mpr (List.mem_append_left _ h)
        exact (CliqueKernelClosure.colour_palette red c d (colour w x) rc rd cd).resolve_left
          (noRed _ here _ hostX (off _ h))
      exact ⟨w,fun h=>off w (List.mem_append_left _ h) rfl,fun h=>off w (List.mem_append_right _ h) rfl,
        fun _ h=>col _ (List.mem_append_left _ h),fun _ h=>col _ (List.mem_append_right _ h)⟩
    by_cases left : 2*m-3≤P.left.length
    · by_cases right : 2*m-3≤P.right.length
      · exact SmallStableClosure.cycle_of_actual_two_cliques seven many colour symmetric red d c rd rc cd.symm
          P.left P.right data.1 data.2.1 data.2.2 left leftUpper right rightUpper
          P.leftClique P.rightClique P.cut
      obtain ⟨w,wl,wr,a,b⟩:=fallback (by omega)
      exact improve seven many colour symmetric red d c rd rc cd.symm
        P.right P.left data.2.1 data.1 (fun x hx y hy=>(data.2.2 y hy x hx).symm)
        (by omega) (by omega) P.rightClique P.leftClique
        (fun x hx y hy=>(symmetric x y).trans (P.cut y hy x hx)) w wr wl b a cycleFree
    obtain ⟨w,wl,wr,a,b⟩:=fallback (by omega)
    exact improve seven many colour symmetric red d c rd rc cd.symm P.left P.right data.1 data.2.1
      data.2.2 (by omega) (by omega) P.leftClique P.rightClique P.cut w wl wr a b cycleFree
  rcases OddTwoColourStability.recruit (by omega : 6≤m) colour symmetric green blue gb host distinct
      (by omega) palette cycleFree with first|second
  · obtain ⟨P⟩ := first
    exact cycleFree (closePartition green blue rg rb gb P)
  · obtain ⟨P⟩ := second
    exact cycleFree (closePartition blue green rb rg gb.symm P)

/-- Exact list-shaped cap required by the J consumer, under the absence
of the target cycle. No stability theorem, partition or kernel exclusion
is supplied as a premise. -/
theorem stable_cap {N m : Nat} (seven : 7≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ xs : List (Fin N),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠red) → xs.length≤4*m-4 := by
  intro xs distinct noRed
  by_cases bound : xs.length≤4*m-4
  · exact bound
  · have room : 4*m-3≤xs.length := by omega
    let chosen := xs.take (4*m-3)
    have chosenSize : chosen.length=4*m-3 := by simp only [chosen,List.length_take,Nat.min_eq_left room]
    have chosenInside : chosen⊆xs := fun _ hx => List.mem_of_mem_take hx
    exact False.elim (cycleFree (cycle_from_stable_list seven many colour symmetric red green blue rg rb gb
      chosen distinct.take chosenSize (fun x hx y hy different => noRed x (chosenInside hx) y (chosenInside hy) different)))

#print axioms Erdos556External.SmallStableCap.stable_cap
end Erdos556External.SmallStableCap

