module
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r0 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready0 : r0.valid (C28ChordBounds.chord 10141282173668590862233499860994)=true :=
  C28LongCover.complete r0 (C28ChordBounds.chord 10141282173668590862233499860994) (by decide +kernel) (C28LongCover.check_sound r0 (by decide +kernel))
theorem value0 : Target.{u} 7 10141282173668590862233499860994 10141282174849191490768649584738 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value1 : Target.{u} 7 10141282173668590862233500385282 10141282174849191490699930632290 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value3 : Target.{u} 7 10141436916173501534767862251522 10141436916173510542585600671842 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value4 : Target.{u} 7 10141436916173501534767862775810 10141436916173510542585601196098 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value7 : Target.{u} 7 10141282173668590862233499860998 10141436917354093155554001420390 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value8 : Target.{u} 7 10141282173668590862783255674886 10141436916173501535386345930854 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value14 : Target.{u} 7 10141282173668590862233499861122 10141282174849191490699930108130 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value15 : Target.{u} 7 10141282173668590862302219337858 10141282174849182483569394843874 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value17 : Target.{u} 7 10141282173668590862233500385410 10141282174849191490699930632386 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value20 : Target.{u} 7 10141436916173501534767862251650 10141436916173510542516881195234 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value21 : Target.{u} 7 10141436916173501534767862775938 10141436916173510542516881719490 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value26 : Target.{u} 7 10141282173668590862233499861126 10141436916173501534836590117094 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value27 : Target.{u} 7 10141282174849182482950911164550 10141436917354093155554001420486 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value29 : Target.{u} 7 10141282173668590862783255675014 10141436916173501535386345930950 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value30 : Target.{u} 7 10141282173668590862783255675046 10141436916173501535386337542374 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value31 : Target.{u} 7 10141282173668590862783264063654 10141436916173501535317626454246 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value38 : Target.{u} 7 10141282176029774103668322467842 10141436919715276396988824027174 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value39 : Target.{u} 7 10141282176029774103668322467970 10141436919715276396920104550566 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value40 : Target.{u} 7 10141282176029774103737041944706 10141436919715276396988824027270 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value41 : Target.{u} 7 10141282176029774103737041944738 10141436918534684776271412723878 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value43 : Target.{u} 7 10141282176029774104218078281730 10141436918534684776821168537638 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value44 : Target.{u} 7 10141282176029774104218078281858 10141436918534684776821168537762 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value45 : Target.{u} 7 10141282176029774104218078281862 10141282176029774104286806147238 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value46 : Target.{u} 7 10141436918534684776752440672390 10141436918534684776752449061030 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value64 : Target.{u} 7 10141282173668590862370938814466 10141436916173510542173283811398 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value65 : Target.{u} 7 10141282176029774103805761421314 10141436918534684776408851677254 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value67 : Target.{u} 7 10141282173668590862370938814498 10141436916173510542173283811426 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value68 : Target.{u} 7 10141282173668590862370938814502 10141282173668599869638921420902 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value69 : Target.{u} 7 10141436916173501534905301205030 10141436916173510542104564334694 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value70 : Target.{u} 7 10141436916173501534974020681766 10141436916173501534974029070438 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value72 : Target.{u} 7 10141282176029774103805761421346 10141436918534684776408851677222 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value75 : Target.{u} 7 10141282173668590862370938814594 10141436916173510542173283811522 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value76 : Target.{u} 7 10141282173668590862370938814598 10141282173668599869638921420998 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value77 : Target.{u} 7 10141436916173501534905301205126 10141436916173510542104564334790 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value78 : Target.{u} 7 10141436916173501534974020681862 10141436916173501534974029070534 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value80 : Target.{u} 7 10141282176029774103805761421442 10141436918534684776408851677318 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value83 : Target.{u} 7 10141282173668590862370938814626 10141282173668599869638921421026 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value84 : Target.{u} 7 10141436916173501534905301205154 10141436916173510542104564334818 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value85 : Target.{u} 7 10141436916173501534974020681890 10141436916173501534974029070562 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value87 : Target.{u} 7 10141282173668590862370938814630 10141282173668599869570201944294 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value88 : Target.{u} 7 10141282173668590862439658291366 10141282173668590862439666680038 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value93 : Target.{u} 7 10141282176029774103805761421474 10141436918534684776340132200614 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value94 : Target.{u} 7 10141282176029774103874480898210 10141436918534684776408843288742 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value98 : Target.{u} 7 10141282173668590862920694628354 10141436916173510542723039625282 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value99 : Target.{u} 7 10141282173668590862920694628358 10141282173668599870188677234758 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value100 : Target.{u} 7 10141436916173501535455057018886 10141436916173510542654320148550 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value101 : Target.{u} 7 10141436916173501535523776495622 10141436916173501535523784884294 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value103 : Target.{u} 7 10141282173668590862920694628482 10141282173668599870188677234882 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value104 : Target.{u} 7 10141436916173501535455057019010 10141436916173510542654320148674 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value105 : Target.{u} 7 10141436916173501535523776495746 10141436916173501535523784884418 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value107 : Target.{u} 7 10141282173668590862920694628486 10141282173668599870119957758150 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value108 : Target.{u} 7 10141282173668590862989414105222 10141282173668590862989422493894 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value113 : Target.{u} 7 10141282173668590862920694628386 10141282173668599870188677234786 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value114 : Target.{u} 7 10141436916173501535455057018914 10141436916173510542654320148578 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value115 : Target.{u} 7 10141436916173501535523776495650 10141436916173501535523784884322 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value117 : Target.{u} 7 10141282173668590862920694628390 10141282173668599870119957758054 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value118 : Target.{u} 7 10141282173668590862989414105126 10141282173668590862989422493798 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value123 : Target.{u} 7 10141282173668590862920694628514 10141282173668599870119957758178 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value124 : Target.{u} 7 10141282173668590862989414105250 10141282173668590862989422493922 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value126 : Target.{u} 7 10141436916173501535455057019042 10141436916173510542654320148642 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value130 : Target.{u} 7 10141282173668590862920694628518 10141282173668590862989414105318 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value137 : Target.{u} 7 10141282176029774104355517235202 10141436918534684776958607491106 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value138 : Target.{u} 7 10141282176029774104355517235206 10141282176029774104424245100582 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value140 : Target.{u} 7 10141282176029774104355517235330 10141282176029774104424245100706 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value141 : Target.{u} 7 10141436918534684776889879625858 10141436918534684776889888014498 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value143 : Target.{u} 7 10141282176029774104355517235334 10141282176029774104355525623974 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value144 : Target.{u} 7 10141282176029774104424236712070 10141282176029774104424245100678 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value145 : Target.{u} 7 10141282176029774104424236712102 10141282176029774104424236712102 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value173 : Target.{u} 7 10141282173668590862233499861002 10141436918534693783951695413326 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value174 : Target.{u} 7 10141282173668590862233499861034 10141436918534693783401939599470 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value175 : Target.{u} 7 10141282173668590862783255674922 10141282176029783111417333022830 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value176 : Target.{u} 7 10141436916173501535317618065450 10141436918534693783951695413354 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value177 : Target.{u} 7 10141436916173501535317618065454 10141436918534684776752440672366 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value179 : Target.{u} 7 10141282173668590862233499861130 10141436918534693783401939599566 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value180 : Target.{u} 7 10141282173668590862783255675018 10141282176029783111417333022926 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value181 : Target.{u} 7 10141436916173501535317618065546 10141436918534693783951695413450 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value182 : Target.{u} 7 10141436916173501535317618065550 10141436918534684776752440672462 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value184 : Target.{u} 7 10141282173668590862233499861162 10141282176029783110867577209070 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value185 : Target.{u} 7 10141436916173501534767862251690 10141436918534693783401939599594 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value186 : Target.{u} 7 10141436916173501534767862251694 10141436918534684776202684858606 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value188 : Target.{u} 7 10141282173668590862783255675050 10141282176029783111417333022954 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value189 : Target.{u} 7 10141282173668590862783255675054 10141282176029774104218078281966 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value191 : Target.{u} 7 10141436916173501535317618065578 10141436918534684776752440672490 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value192 : Target.{u} 7 10141436916173510542516872806570 10141436918534693783951695413418 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value194 : Target.{u} 7 10141436916173501535317618065582 10141436916173501535317618065646 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value202 : Target.{u} 7 10141282173668590862370938814474 10141436918534693783539378552910 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value203 : Target.{u} 7 10141282173668590862920694628362 10141282176029783111554771976270 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value204 : Target.{u} 7 10141436916173501535455057018890 10141436918534693784089134366794 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value205 : Target.{u} 7 10141436916173501535455057018894 10141436918534684776889879625806 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value206 : Target.{u} 7 10141436916173510542654311759886 10141436916173510542654311759950 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value208 : Target.{u} 7 10141282173668590862370938814506 10141282176029783111005016162414 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value209 : Target.{u} 7 10141436916173501534905301205034 10141436918534693783539378552938 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value210 : Target.{u} 7 10141436916173501534905301205038 10141436918534684776340123811950 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value212 : Target.{u} 7 10141282173668590862920694628394 10141282176029783111554771976298 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value213 : Target.{u} 7 10141282173668590862920694628398 10141282176029774104355517235310 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value214 : Target.{u} 7 10141282173668599870119949369390 10141282173668599870119949369454 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value216 : Target.{u} 7 10141436916173501535455057018922 10141436918534684776889879625834 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value217 : Target.{u} 7 10141436916173510542654311759914 10141436918534693784089134366762 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value222 : Target.{u} 7 10141282173668590862370938814602 10141282176029783111005016162510 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value223 : Target.{u} 7 10141436916173501534905301205130 10141436918534693783539378553034 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value224 : Target.{u} 7 10141436916173501534905301205134 10141436918534684776340123812046 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value226 : Target.{u} 7 10141282173668590862920694628490 10141282176029783111554771976394 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value227 : Target.{u} 7 10141282173668590862920694628494 10141282176029774104355517235406 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value228 : Target.{u} 7 10141282173668599870119949369486 10141282173668599870119949369550 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value230 : Target.{u} 7 10141436916173501535455057019018 10141436918534684776889879625930 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value231 : Target.{u} 7 10141436916173510542654311760010 10141436918534693784089134366858 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value236 : Target.{u} 7 10141282173668590862370938814634 10141282176029783111005016162538 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value237 : Target.{u} 7 10141282173668590862370938814638 10141282176029774103805761421550 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value239 : Target.{u} 7 10141436916173501534905301205162 10141436918534684776340123812074 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value240 : Target.{u} 7 10141436916173510542104555946154 10141436916173510542104555946218 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value244 : Target.{u} 7 10141282173668590862920694628522 10141282176029774104355517235434 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value245 : Target.{u} 7 10141282173668599870119949369514 10141282176029783111554771976362 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value247 : Target.{u} 7 10141282173668590862920694628526 10141282176029774104355517235374 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value248 : Target.{u} 7 10141282173668590862920694628590 10141282173668590862920694628590 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value252 : Target.{u} 7 10141436916173501535455057019050 10141436918534684776889879625898 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value253 : Target.{u} 7 10141436916173510542654311760042 10141436916173510542654311760042 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value262 : Target.{u} 7 10141282173668590862233500385290 10141436916173510541967121711306 :=
  C26LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long7
