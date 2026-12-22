module
import all C13DefectPacking
import all Erdos556.IndexedPaths

/-! Christian Hissibini, private. Prescribed eleven-edge paths
in the near-complete bipartite remainder at order 36. -/
namespace Erdos556External.C13Order37SparseCut

open RamseyC9 C13BipartiteDefects
open Erdos556Splices Erdos556.IndexedPaths
open scoped BigOperators Classical
set_option autoImplicit false

private noncomputable def good {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) :
    Finset (Fin n) := by
  classical
  exact (side part c).filter (fun u=>(defects G part c u).card≤3)

private theorem good_data {n : Nat} {G : Graph n} {part : Fin n→Bool} {c : Bool} {u : Fin n}
    (h : u∈good G part c) : u∈side part c ∧ (defects G part c u).card≤3 := Finset.mem_filter.mp h

private theorem neighbours_count {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (u : Fin n) :
    ((side part (!c)).filter (G.Adj u)).card+(defects G part c u).card=(side part (!c)).card := by
  classical
  exact Finset.card_filter_add_card_filter_not ..

private theorem good_supply {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j)
    (floor : (side part c).card*(side part (!c)).card≤G.edgeCount+16)
    (size : 16≤(side part c).card) (v : Fin n) : 11≤((good G part c).erase v).card := by
  classical
  let bad := (side part c).filter (fun u=>¬(defects G part c u).card≤3)
  have split : (good G part c).card+bad.card=(side part c).card :=
    Finset.card_filter_add_card_filter_not ..
  have sum := oriented G part proper c
  have payment : 4*bad.card≤∑ u∈side part c,(defects G part c u).card := by
    have partSum := Finset.sum_le_sum_of_subset (f:=fun u=>(defects G part c u).card)
      (show bad⊆side part c from Finset.filter_subset ..)
    have defectsSum := Finset.sum_le_sum (s:=bad)
      (fun u h=>show 4≤(defects G part c u).card from by have := (Finset.mem_filter.mp h).2;omega)
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at defectsSum
    exact defectsSum.trans partSum
  have cap : bad.card≤4 := by omega
  by_cases mem : v∈good G part c
  · rw [Finset.card_erase_of_mem mem]
    omega
  rw [Finset.erase_eq_of_notMem mem]
  omega

private theorem starts {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j)
    (floor : (side part c).card*(side part (!c)).card≤G.edgeCount+16)
    (sizeB : 16≤(side part (!c)).card) (u : Fin n) (hu : u∈side part c) (v : Fin n)
    (two : 2≤((side part (!c)).filter (G.Adj u)).card) :
    ∃ z∈(good G part (!c)).erase v,G.Adj u z := by
  classical
  let all := (side part (!c)).filter (G.Adj u)
  let options := all.erase v
  by_contra none
  have only (z : Fin n) (hz : z∈options) : 4≤(defects G part (!c) z).card := by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hz
    obtain ⟨inside,linked⟩ := Finset.mem_filter.mp h
    by_contra! low
    exact none ⟨z,Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨inside,by omega⟩⟩,linked⟩
  have optionSize : all.card≤options.card+1 := by
    by_cases mem : v∈all
    · have eq := Finset.card_erase_add_one mem
      exact le_of_eq eq.symm
    change all.card≤(all.erase v).card+1
    rw [Finset.erase_eq_of_notMem mem]
    omega
  have lose := neighbours_count G part c u
  change all.card+(defects G part c u).card=(side part (!c)).card at lose
  have bound := C13DefectPacking.pays G part proper c {u} options ∅ ∅
    (Finset.singleton_subset_iff.mpr hu)
    (fun z hz=>(Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).1)
    (Finset.empty_subset _) (Finset.empty_subset _) (by simp) (by simp) (by simp)
  simp only [Finset.sum_singleton,Finset.card_empty,Nat.zero_mul,Nat.add_zero,
    Finset.card_singleton,Nat.one_mul] at bound
  have allBad := Finset.sum_le_sum (s:=options) only
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at allBad
  change 2≤all.card at two
  omega

private theorem chain {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (left right : Finset (Fin n)) (aRoom : 11≤left.card) (bRoom : 11≤right.card)
    (lGood : ∀ x∈left,x∈good G part c) (rGood : ∀ x∈right,x∈good G part (!c))
    {aEnd bStart : Fin n} (ha : aEnd∈left) (hb : bStart∈right) :
    ∃ p : G.SimplePath 9 bStart aEnd,∀ i,p.vertex i∈left∪right := by
  classical
  have lHome (a : Fin n) (ha : a∈left) : part a=c :=
    (member part c a).mp (good_data (lGood a ha)).1
  have rHome (b : Fin n) (hb : b∈right) : part b= !c :=
    (member part (!c) b).mp (good_data (rGood b hb)).1
  have apart (a : Fin n) (ha : a∈left) (b : Fin n) (hb : b∈right) : a≠b := by
    intro eq
    have diff := (lHome a ha).symm.trans (eq.symm ▸ rHome b hb)
    cases c <;> contradiction
  have lRoom (b : Fin n) (hb : b∈right) (used : Finset (Fin n)) (few : used.card≤4) :
      ∃ a∈left,a∉used ∧ G.Adj b a := by
    have low := (good_data (rGood b hb)).2
    let forbidden := defects G part (!c) b∪used
    have count := Finset.card_union_le (defects G part (!c) b) used
    have nonempty : (left\forbidden).Nonempty := by
      by_contra no
      have sub : left⊆forbidden := fun x hx=>Classical.byContradiction (fun hx'=>no ⟨x,Finset.mem_sdiff.mpr ⟨hx,hx'⟩⟩)
      have fit := Finset.card_le_card sub
      change left.card≤(defects G part (!c) b∪used).card at fit
      omega
    obtain ⟨a,home⟩ := nonempty
    obtain ⟨onL,escape⟩ := Finset.mem_sdiff.mp home
    refine ⟨a,onL,fun h=>escape (Finset.mem_union_right _ h),?_⟩
    by_contra miss
    have loc : a∈side part (!(!c)) := by rw [Bool.not_not];exact (good_data (lGood a onL)).1
    exact escape (Finset.mem_union_left _ (defects_spec.mpr ⟨loc,miss⟩))
  have rRoom (x y : Fin n) (hx : x∈left) (hy : y∈left)
      (used : Finset (Fin n)) (few : used.card≤4) :
      ∃ b∈right,b∉used ∧ G.Adj x b ∧ G.Adj y b := by
    have lx := (good_data (lGood x hx)).2
    have ly := (good_data (lGood y hy)).2
    let banned := defects G part c x ∪ defects G part c y
    have budget : banned.card≤6 := by
      have h := Finset.card_union_le (defects G part c x) (defects G part c y)
      change banned.card≤_ at h
      omega
    have nonempty : (right\(banned∪used)).Nonempty := by
      by_contra no
      have sub : right⊆banned∪used :=
        fun x hx=>Classical.byContradiction (fun hx'=>no ⟨x,Finset.mem_sdiff.mpr ⟨hx,hx'⟩⟩)
      have fit := Finset.card_le_card sub
      have upper := Finset.card_union_le banned used
      omega
    obtain ⟨b,mem⟩ := nonempty
    obtain ⟨onR,off⟩ := Finset.mem_sdiff.mp mem
    have shade := (good_data (rGood b onR)).1
    refine ⟨b,onR,fun h=>off (Finset.mem_union_right _ h),?_,?_⟩
    · by_contra miss
      exact off (Finset.mem_union_left _ (Finset.mem_union_left _ (defects_spec.mpr ⟨shade,miss⟩)))
    by_contra miss
    exact off (Finset.mem_union_left _ (Finset.mem_union_right _ (defects_spec.mpr ⟨shade,miss⟩)))
  obtain ⟨a₀,ma₀,da₀,ba₀⟩ := lRoom bStart hb {aEnd} (by simp)
  obtain ⟨b₁,mb₁,db₁,ab₁,ba₁⟩ : ∃ b∈right,b∉({bStart} : Finset (Fin n)) ∧ G.Adj a₀ b ∧ G.Adj aEnd b :=
    rRoom a₀ aEnd ma₀ ha {bStart} (by simp)
  obtain ⟨a₁,ma₁,da₁,ba₁'⟩ := lRoom b₁ mb₁ {aEnd,a₀} (by
    grw [Finset.card_insert_le];simp)
  obtain ⟨a₂,ma₂,da₂,ba₂⟩ := lRoom b₁ mb₁ {aEnd,a₀,a₁} (by
    grw [Finset.card_insert_le,Finset.card_insert_le];simp)
  obtain ⟨a₃,ma₃,da₃,ba₃⟩ := lRoom b₁ mb₁ {aEnd,a₀,a₁,a₂} (by
    grw [Finset.card_insert_le,Finset.card_insert_le,Finset.card_insert_le];simp)
  obtain ⟨b₂,mb₂,db₂,ab₂,ba₂'⟩ := rRoom a₀ a₁ ma₀ ma₁ {bStart,b₁} (by
    grw [Finset.card_insert_le];simp)
  obtain ⟨b₃,mb₃,db₃,ab₃,ba₃'⟩ := rRoom a₁ a₂ ma₁ ma₂ {bStart,b₁,b₂} (by
    grw [Finset.card_insert_le,Finset.card_insert_le];simp)
  obtain ⟨b₄,mb₄,db₄,ab₄,ba₄⟩ := rRoom a₂ a₃ ma₂ ma₃ {bStart,b₁,b₂,b₃} (by
    grw [Finset.card_insert_le,Finset.card_insert_le,Finset.card_insert_le];simp)
  let zs := [bStart,a₀,b₂,a₁,b₃,a₂,b₄,a₃,b₁,aEnd]
  have once : zs.Nodup := by
    dsimp only [zs]
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨(apart a₀ ma₀ bStart hb).symm,
          by intro eq;exact db₂ (by simp [←eq]),
          (apart a₁ ma₁ bStart hb).symm,
          by intro eq;exact db₃ (by simp [←eq]),
          (apart a₂ ma₂ bStart hb).symm,
          by intro eq;exact db₄ (by simp [←eq]),
          (apart a₃ ma₃ bStart hb).symm,
          by intro eq;exact db₁ (by simp [←eq]),
          (apart aEnd ha bStart hb).symm⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨apart a₀ ma₀ b₂ mb₂,
          by intro eq;exact da₁ (by simp [←eq]),
          apart a₀ ma₀ b₃ mb₃,
          by intro eq;exact da₂ (by simp [←eq]),
          apart a₀ ma₀ b₄ mb₄,
          by intro eq;exact da₃ (by simp [←eq]),
          apart a₀ ma₀ b₁ mb₁,
          by intro eq;exact da₀ (by simp [eq])⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨(apart a₁ ma₁ b₂ mb₂).symm,
          by intro eq;exact db₃ (by simp [←eq]),
          (apart a₂ ma₂ b₂ mb₂).symm,
          by intro eq;exact db₄ (by simp [←eq]),
          (apart a₃ ma₃ b₂ mb₂).symm,
          by intro eq;exact db₂ (by simp [eq]),
          (apart aEnd ha b₂ mb₂).symm⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨apart a₁ ma₁ b₃ mb₃,
          by intro eq;exact da₂ (by simp [←eq]),
          apart a₁ ma₁ b₄ mb₄,
          by intro eq;exact da₃ (by simp [←eq]),
          apart a₁ ma₁ b₁ mb₁,
          by intro eq;exact da₁ (by simp [eq])⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨(apart a₂ ma₂ b₃ mb₃).symm,
          by intro eq;exact db₄ (by simp [←eq]),
          (apart a₃ ma₃ b₃ mb₃).symm,
          by intro eq;exact db₃ (by simp [eq]),
          (apart aEnd ha b₃ mb₃).symm⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨apart a₂ ma₂ b₄ mb₄,
          by intro eq;exact da₃ (by simp [←eq]),
          apart a₂ ma₂ b₁ mb₁,
          by intro eq;exact da₂ (by simp [eq])⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨(apart a₃ ma₃ b₄ mb₄).symm,
          by intro eq;exact db₄ (by simp [eq]),
          (apart aEnd ha b₄ mb₄).symm⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨apart a₃ ma₃ b₁ mb₁,
          by intro eq;exact da₃ (by simp [eq])⟩
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · simpa only [List.mem_singleton] using (show b₁≠aEnd from (apart aEnd ha b₁ mb₁).symm)
    exact List.nodup_singleton _
  have path : Simple G.Adj zs := by
    refine ⟨once,?_⟩
    apply Chain.cons ba₀
    apply Chain.cons ab₂
    apply Chain.cons (G.symmetric ba₂')
    apply Chain.cons ab₃
    apply Chain.cons (G.symmetric ba₃')
    apply Chain.cons ab₄
    apply Chain.cons (G.symmetric ba₄)
    apply Chain.cons (G.symmetric ba₃)
    apply Chain.cons (G.symmetric ba₁)
    exact Chain.single _
  let P : Erdos556.OddWindows.Path G.Adj 10 := ofList zs path rfl
  refine ⟨⟨P.vertex,P.injective,rfl,rfl,P.step⟩,?_⟩
  intro i
  change P.vertex i∈left∪right
  have mem : P.vertex i∈zs := List.getElem_mem _
  simp only [zs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h <;> rw [h]
  exacts [Finset.mem_union_right _ hb, Finset.mem_union_left _ ma₀, Finset.mem_union_right _ mb₂,
    Finset.mem_union_left _ ma₁, Finset.mem_union_right _ mb₃, Finset.mem_union_left _ ma₂,
    Finset.mem_union_right _ mb₄, Finset.mem_union_left _ ma₃, Finset.mem_union_right _ mb₁,
    Finset.mem_union_left _ ha]

theorem prescribed {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j)
    (floor : (side part c).card*(side part (!c)).card≤G.edgeCount+16)
    (bigLeft : 16≤(side part c).card) (bigRight : 16≤(side part (!c)).card)
    (x y : Fin n) (hx : x∈side part c) (hy : y∈side part (!c))
    (xAtLeast : 2≤((side part (!c)).filter (G.Adj x)).card)
    (yAtLeast : 2≤((side part c).filter (G.Adj y)).card) :
    Nonempty (G.SimplePath 11 x y) := by
  classical
  let L := (good G part c).erase x
  let R := (good G part (!c)).erase y
  have reverseFloor : (side part (!c)).card*(side part (!(!c))).card≤G.edgeCount+16 := by
    simpa only [Bool.not_not,Nat.mul_comm] using floor
  obtain ⟨b,hb,xb⟩ := starts G part c proper floor bigRight x hx y xAtLeast
  have yRoom : 2≤((side part (!(!c))).filter (G.Adj y)).card := by simpa using yAtLeast
  obtain ⟨a,ha,ya⟩ := starts G part (!c) proper reverseFloor (by simpa using bigLeft) y hy x yRoom
  obtain ⟨p,on⟩ := chain G part c L R (good_supply G part c proper floor bigLeft x)
    (good_supply G part (!c) proper reverseFloor bigRight y)
    (fun z hz=>Finset.mem_of_mem_erase hz) (fun z hz=>Finset.mem_of_mem_erase hz) (by simpa only [L,Bool.not_not] using ha) hb
  have notX (i : Fin 10) : p.vertex i≠x := by
    rcases Finset.mem_union.mp (on i) with left|right
    · exact (Finset.mem_erase.mp left).1
    intro eq
    have atR := (member part (!c) _).mp (good_data (Finset.mem_of_mem_erase right)).1
    rw [eq,(member part c x).mp hx] at atR
    cases c <;> contradiction
  have notY (i : Fin 10) : p.vertex i≠y := by
    rcases Finset.mem_union.mp (on i) with left|right
    · intro eq
      have atL := (member part c _).mp (good_data (Finset.mem_of_mem_erase left)).1
      rw [eq,(member part (!c) y).mp hy] at atL
      cases c <;> contradiction
    exact (Finset.mem_erase.mp right).1
  let q := p.reverse.snoc x (fun i=>notX i.rev) (G.symmetric xb)
  have qAway (i : Fin 11) : q.vertex i≠y := by
    induction i using Fin.lastCases with
    | last =>
      rw [q.last]
      intro eq
      have r := (member part (!c) y).mp hy
      rw [←eq,(member part c x).mp hx] at r
      cases c <;> contradiction
    | cast i => simpa [q,RamseyC9.Graph.SimplePath.snoc,RamseyC9.Graph.SimplePath.reverse] using notY i.rev
  exact ⟨q.reverse.snoc y (fun i=>qAway i.rev) (G.symmetric ya)⟩

#print axioms prescribed
end Erdos556External.C13Order37SparseCut
