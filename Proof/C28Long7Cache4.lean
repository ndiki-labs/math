module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r119 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready119 : r119.valid (C28ChordBounds.chord 10141282173668590862920694628358)=true :=
  C28LongCover.complete r119 (C28ChordBounds.chord 10141282173668590862920694628358) (by decide +kernel) (C28LongCover.check_sound r119 (by decide +kernel))
theorem value119 : Target.{u} 7 10141282173668590862920694628358 10141282173668599870188677234758 :=
  C28LongNumeric.leaf r119 (by decide) (by decide) ready119 (by decide +kernel) (by decide +kernel)
theorem value130 : Target.{u} 7 10141282173668590862920694628390 10141282173668599870119957758054 :=
  C28LongNumeric.leaf r119 (by decide) (by decide) ready119 (by decide +kernel) (by decide +kernel)
theorem value152 : Target.{u} 7 10141282173668590862920694628486 10141282173668599870119957758150 :=
  C28LongNumeric.leaf r119 (by decide) (by decide) ready119 (by decide +kernel) (by decide +kernel)
theorem value176 : Target.{u} 7 10141282173668590862920694628518 10141282173668590862920703017190 :=
  C28LongNumeric.leaf r119 (by decide) (by decide) ready119 (by decide +kernel) (by decide +kernel)
theorem value231 : Target.{u} 7 10141282173668590862920694628494 10141282176029774104355517235406 :=
  C28LongNumeric.leaf r119 (by decide) (by decide) ready119 (by decide +kernel) (by decide +kernel)
theorem value277 : Target.{u} 7 10141282173668590862920694628526 10141282176029774104355517235374 :=
  C28LongNumeric.leaf r119 (by decide) (by decide) ready119 (by decide +kernel) (by decide +kernel)
private def r120 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready120 : r120.valid (C28ChordBounds.chord 10141436916173501535455057018886)=true :=
  C28LongCover.complete r120 (C28ChordBounds.chord 10141436916173501535455057018886) (by decide +kernel) (C28LongCover.check_sound r120 (by decide +kernel))
theorem value120 : Target.{u} 7 10141436916173501535455057018886 10141436916173510542654320148550 :=
  C28LongNumeric.leaf r120 (by decide) (by decide) ready120 (by decide +kernel) (by decide +kernel)
theorem value243 : Target.{u} 7 10141436916173501535455057018894 10141436918534684776889879625806 :=
  C28LongNumeric.leaf r120 (by decide) (by decide) ready120 (by decide +kernel) (by decide +kernel)
private def r127 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready127 : r127.valid (C28ChordBounds.chord 10141436916173501535455057018882)=true :=
  C28LongCover.complete r127 (C28ChordBounds.chord 10141436916173501535455057018882) (by decide +kernel) (C28LongCover.check_sound r127 (by decide +kernel))
theorem value127 : Target.{u} 7 10141436916173501535455057018914 10141436916173510542654320148578 :=
  C28LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
theorem value149 : Target.{u} 7 10141436916173501535455057019010 10141436916173510542654320148674 :=
  C28LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
theorem value169 : Target.{u} 7 10141436916173501535455057019042 10141436916173501535455065407714 :=
  C28LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
theorem value236 : Target.{u} 7 10141436916173501535455057019018 10141436918534684776889879625930 :=
  C28LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
theorem value286 : Target.{u} 7 10141436916173501535455057018922 10141436918534684776889879625834 :=
  C28LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
theorem value292 : Target.{u} 7 10141436916173501535455057019050 10141436918534684776889879625898 :=
  C28LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
private def r128 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready128 : r128.valid (C28ChordBounds.chord 10141436916173501535523776495618)=true :=
  C28LongCover.complete r128 (C28ChordBounds.chord 10141436916173501535523776495618) (by decide +kernel) (C28LongCover.check_sound r128 (by decide +kernel))
theorem value128 : Target.{u} 7 10141436916173501535523776495650 10141436916173501535523784884322 :=
  C28LongNumeric.leaf r128 (by decide) (by decide) ready128 (by decide +kernel) (by decide +kernel)
private def r131 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready131 : r131.valid (C28ChordBounds.chord 10141282173668590862989414105090)=true :=
  C28LongCover.complete r131 (C28ChordBounds.chord 10141282173668590862989414105090) (by decide +kernel) (C28LongCover.check_sound r131 (by decide +kernel))
theorem value131 : Target.{u} 7 10141282173668590862989414105126 10141282173668590862989422493798 :=
  C28LongNumeric.leaf r131 (by decide) (by decide) ready131 (by decide +kernel) (by decide +kernel)
theorem value153 : Target.{u} 7 10141282173668590862989414105222 10141282173668590862989422493894 :=
  C28LongNumeric.leaf r131 (by decide) (by decide) ready131 (by decide +kernel) (by decide +kernel)
theorem value167 : Target.{u} 7 10141282173668590862989414105250 10141282173668590862989422493922 :=
  C28LongNumeric.leaf r131 (by decide) (by decide) ready131 (by decide +kernel) (by decide +kernel)
theorem value177 : Target.{u} 7 10141282173668590862989414105254 10141282173668590862989414105318 :=
  C28LongNumeric.leaf r131 (by decide) (by decide) ready131 (by decide +kernel) (by decide +kernel)
private def r133 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready133 : r133.valid (C28ChordBounds.chord 10141436916173501535455057018886)=true :=
  C28LongCover.complete r133 (C28ChordBounds.chord 10141436916173501535455057018886) (by decide +kernel) (C28LongCover.check_sound r133 (by decide +kernel))
theorem value133 : Target.{u} 7 10141436916173501535455057018918 10141436916173501535455065407590 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value134 : Target.{u} 7 10141436916173510542654311759910 10141436916173510542654320148518 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value155 : Target.{u} 7 10141436916173501535455057019014 10141436916173501535455065407686 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value156 : Target.{u} 7 10141436916173510542654311760006 10141436916173510542654320148614 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value183 : Target.{u} 7 10141436916173501535455057019046 10141436916173501535455065407718 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value184 : Target.{u} 7 10141436916173510542654311760038 10141436916173510542654320148646 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value246 : Target.{u} 7 10141436916173501535455057019022 10141436918534684776889879625870 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value247 : Target.{u} 7 10141436916173501535455057019086 10141436916173501535455057019086 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value249 : Target.{u} 7 10141436916173510542654311760014 10141436916173510542654311760014 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
private def weave250 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,769⟩
  | 9 => ⟨2,769⟩
  | 10 => ⟨3,12801⟩
  | 11 => ⟨4,217601⟩
  | 15 => ⟨3,17153⟩
  | 16 => ⟨3,17153⟩
  | 17 => ⟨4,274945⟩
  | 20 => ⟨2,1537⟩
  | 21 => ⟨2,1537⟩
  | 22 => ⟨3,26369⟩
  | 23 => ⟨4,414209⟩
  | 38 => ⟨2,259⟩
  | 39 => ⟨2,259⟩
  | 40 => ⟨3,4611⟩
  | 41 => ⟨4,75523⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1107⟩
  | 52 => ⟨3,17699⟩
  | 53 => ⟨4,283139⟩
  | 56 => ⟨2,1539⟩
  | 57 => ⟨2,1539⟩
  | 58 => ⟨3,26371⟩
  | 59 => ⟨4,414211⟩
  | 75 => ⟨3,4148⟩
  | 76 => ⟨3,4148⟩
  | 77 => ⟨4,73780⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,852⟩
  | 82 => ⟨3,12884⟩
  | 83 => ⟨4,197204⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,24628⟩
  | 95 => ⟨4,421940⟩
  | 110 => ⟨2,262⟩
  | 111 => ⟨2,262⟩
  | 112 => ⟨3,4614⟩
  | 113 => ⟨4,74502⟩
  | 116 => ⟨2,774⟩
  | 117 => ⟨2,774⟩
  | 118 => ⟨3,12806⟩
  | 119 => ⟨4,205062⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,17158⟩
  | 125 => ⟨4,274950⟩
  | _ => ⟨0,0⟩
theorem value250 : Target.{u} 7 10141436916173510542654311760078 10141436916173510542654311760078 :=
  of_rule r133 (C28Q7Pressure.specialCP r133) (C28LongRuleMono.from_mask r133 ready133 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141436916173510542654311760078 r133 (by decide +kernel) (by decide +kernel)
      false weave250 (by decide +kernel))
theorem value304 : Target.{u} 7 10141436916173501535455057018926 10141436916173510542654311760046 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
theorem value307 : Target.{u} 7 10141436916173501535455057018990 10141436916173501535455057019118 :=
  C28LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
private def weave308 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,769⟩
  | 9 => ⟨2,769⟩
  | 10 => ⟨3,12801⟩
  | 11 => ⟨4,217601⟩
  | 15 => ⟨3,17153⟩
  | 16 => ⟨3,17153⟩
  | 17 => ⟨4,274945⟩
  | 20 => ⟨2,1537⟩
  | 21 => ⟨2,1537⟩
  | 22 => ⟨3,25857⟩
  | 23 => ⟨4,414209⟩
  | 38 => ⟨2,259⟩
  | 39 => ⟨2,259⟩
  | 40 => ⟨3,4611⟩
  | 41 => ⟨4,75011⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1107⟩
  | 52 => ⟨3,17667⟩
  | 53 => ⟨4,283139⟩
  | 56 => ⟨2,1539⟩
  | 57 => ⟨2,1539⟩
  | 58 => ⟨3,25859⟩
  | 59 => ⟨4,414211⟩
  | 75 => ⟨3,4148⟩
  | 76 => ⟨3,4148⟩
  | 77 => ⟨4,73780⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,852⟩
  | 82 => ⟨3,12372⟩
  | 83 => ⟨4,204884⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,24628⟩
  | 95 => ⟨4,413748⟩
  | 110 => ⟨2,262⟩
  | 111 => ⟨2,262⟩
  | 112 => ⟨3,4614⟩
  | 113 => ⟨4,74502⟩
  | 116 => ⟨2,774⟩
  | 117 => ⟨2,774⟩
  | 118 => ⟨3,12806⟩
  | 119 => ⟨4,205062⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,17158⟩
  | 125 => ⟨4,274950⟩
  | _ => ⟨0,0⟩
theorem value308 : Target.{u} 7 10141436916173510542654311759982 10141436916173510542654311759982 :=
  of_rule r133 (C28Q7Pressure.specialCP r133) (C28LongRuleMono.from_mask r133 ready133 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141436916173510542654311759982 r133 (by decide +kernel) (by decide +kernel)
      false weave308 (by decide +kernel))
private def weave309 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,769⟩
  | 9 => ⟨2,769⟩
  | 10 => ⟨3,12801⟩
  | 11 => ⟨4,217601⟩
  | 15 => ⟨3,17153⟩
  | 16 => ⟨3,17153⟩
  | 17 => ⟨4,274945⟩
  | 20 => ⟨2,1537⟩
  | 21 => ⟨2,1537⟩
  | 22 => ⟨3,25857⟩
  | 23 => ⟨4,414209⟩
  | 38 => ⟨2,259⟩
  | 39 => ⟨2,259⟩
  | 40 => ⟨3,4611⟩
  | 41 => ⟨4,75011⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1107⟩
  | 52 => ⟨3,17667⟩
  | 53 => ⟨4,283139⟩
  | 56 => ⟨2,1539⟩
  | 57 => ⟨2,1539⟩
  | 58 => ⟨3,25859⟩
  | 59 => ⟨4,414211⟩
  | 75 => ⟨3,4148⟩
  | 76 => ⟨3,4148⟩
  | 77 => ⟨4,73780⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,852⟩
  | 82 => ⟨3,12372⟩
  | 83 => ⟨4,204884⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,24628⟩
  | 95 => ⟨4,413748⟩
  | 110 => ⟨2,262⟩
  | 111 => ⟨2,262⟩
  | 112 => ⟨3,4614⟩
  | 113 => ⟨4,74502⟩
  | 116 => ⟨2,774⟩
  | 117 => ⟨2,774⟩
  | 118 => ⟨3,12806⟩
  | 119 => ⟨4,205062⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,17158⟩
  | 125 => ⟨4,274950⟩
  | _ => ⟨0,0⟩
theorem value309 : Target.{u} 7 10141436916173510542654311760110 10141436916173510542654311760110 :=
  of_rule r133 (C28Q7Pressure.specialCP r133) (C28LongRuleMono.from_mask r133 ready133 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141436916173510542654311760110 r133 (by decide +kernel) (by decide +kernel)
      false weave309 (by decide +kernel))
private def r136 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(0,4),1898136928,0,3⟩],[]⟩]⟩
private theorem ready136 : r136.valid (C28ChordBounds.chord 10141282173668599869570201944134)=true :=
  C28LongCover.complete r136 (C28ChordBounds.chord 10141282173668599869570201944134) (by decide +kernel) (C28LongCover.check_sound r136 (by decide +kernel))
theorem value136 : Target.{u} 7 10141436916173510542654320148582 10141436916173510542654320148582 :=
  C28LongNumeric.leaf r136 (by decide) (by decide) ready136 (by decide +kernel) (by decide +kernel)
theorem value158 : Target.{u} 7 10141436916173510542654320148678 10141436916173510542654320148678 :=
  C28LongNumeric.leaf r136 (by decide) (by decide) ready136 (by decide +kernel) (by decide +kernel)
theorem value181 : Target.{u} 7 10141282173668599870119957758182 10141282173668599870119957758182 :=
  C28LongNumeric.leaf r136 (by decide) (by decide) ready136 (by decide +kernel) (by decide +kernel)
theorem value186 : Target.{u} 7 10141436916173510542654320148710 10141436916173510542654320148710 :=
  C28LongNumeric.leaf r136 (by decide) (by decide) ready136 (by decide +kernel) (by decide +kernel)
private def r137 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31516213776⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready137 : r137.valid (C28ChordBounds.chord 10141436916173501535523776495618)=true :=
  C28LongCover.complete r137 (C28ChordBounds.chord 10141436916173501535523776495618) (by decide +kernel) (C28LongCover.check_sound r137 (by decide +kernel))
theorem value137 : Target.{u} 7 10141436916173501535523776495654 10141436916173501535523784884262 :=
  C28LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
theorem value138 : Target.{u} 7 10141436916173501535523776495718 10141436916173501535523776495718 :=
  C28LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
theorem value172 : Target.{u} 7 10141436916173501535523776495778 10141436916173501535523784884386 :=
  C28LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
theorem value173 : Target.{u} 7 10141436916173501535523776495842 10141436916173501535523776495842 :=
  C28LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
theorem value187 : Target.{u} 7 10141436916173501535523776495782 10141436916173501535523784884390 :=
  C28LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
theorem value188 : Target.{u} 7 10141436916173501535523776495846 10141436916173501535523776495846 :=
  C28LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
private def r163 : Rule 7 := ⟨1,1985229328,4,25923,3,6,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready163 : r163.valid (C28ChordBounds.chord 10141436918534684776271404335106)=true :=
  C28LongCover.complete r163 (C28ChordBounds.chord 10141436918534684776271404335106) (by decide +kernel) (C28LongCover.check_sound r163 (by decide +kernel))
theorem value163 : Target.{u} 7 10141436918534684776958599102594 10141436918534684776958607491206 :=
  C28LongNumeric.leaf r163 (by decide) (by decide) ready163 (by decide +kernel) (by decide +kernel)
private def r170 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready170 : r170.valid (C28ChordBounds.chord 10141436916173510542654311759874)=true :=
  C28LongCover.complete r170 (C28ChordBounds.chord 10141436916173510542654311759874) (by decide +kernel) (C28LongCover.check_sound r170 (by decide +kernel))
theorem value170 : Target.{u} 7 10141436916173510542654311760034 10141436916173510542654320148642 :=
  C28LongNumeric.leaf r170 (by decide) (by decide) ready170 (by decide +kernel) (by decide +kernel)
theorem value237 : Target.{u} 7 10141436916173510542654311760010 10141436916173510542654311760074 :=
  C28LongNumeric.leaf r170 (by decide) (by decide) ready170 (by decide +kernel) (by decide +kernel)
theorem value287 : Target.{u} 7 10141436916173510542654311759914 10141436916173510542654311759978 :=
  C28LongNumeric.leaf r170 (by decide) (by decide) ready170 (by decide +kernel) (by decide +kernel)
theorem value293 : Target.{u} 7 10141436916173510542654311760042 10141436916173510542654311760042 :=
  C28LongNumeric.leaf r170 (by decide) (by decide) ready170 (by decide +kernel) (by decide +kernel)
private def r171 : Rule 7 := ⟨1,1985229328,4,17185,1,4,[⟨(1,2),31763671056⟩,⟨(1,3),30627022176⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[]⟩
private theorem ready171 : r171.valid (C28ChordBounds.chord 10141282173668599870119949369410)=true :=
  C28LongCover.complete r171 (C28ChordBounds.chord 10141282173668599870119949369410) (by decide +kernel) (C28LongCover.check_sound r171 (by decide +kernel))
theorem value171 : Target.{u} 7 10141436916173510542654311760098 10141436916173510542654320148706 :=
  C28LongNumeric.leaf r171 (by decide) (by decide) ready171 (by decide +kernel) (by decide +kernel)
theorem value296 : Target.{u} 7 10141436916173510542654311760106 10141436916173510542654311760106 :=
  C28LongNumeric.leaf r171 (by decide) (by decide) ready171 (by decide +kernel) (by decide +kernel)
private def r178 : Rule 7 := ⟨1,1985229328,4,25923,3,6,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30370203216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready178 : r178.valid (C28ChordBounds.chord 10141282173668590862439666679842)=true :=
  C28LongCover.complete r178 (C28ChordBounds.chord 10141282173668590862439666679842) (by decide +kernel) (C28LongCover.check_sound r178 (by decide +kernel))
theorem value178 : Target.{u} 7 10141282173668590862989422493862 10141282173668590862989422493926 :=
  C28LongNumeric.leaf r178 (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
private def r179 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31814136336⟩],[]⟩
private theorem ready179 : r179.valid (C28ChordBounds.chord 10141282173668599870119949369350)=true :=
  C28LongCover.complete r179 (C28ChordBounds.chord 10141282173668599870119949369350) (by decide +kernel) (C28LongCover.check_sound r179 (by decide +kernel))
theorem value179 : Target.{u} 7 10141282173668599870119949369510 10141282173668599870119957758118 :=
  C28LongNumeric.leaf r179 (by decide) (by decide) ready179 (by decide +kernel) (by decide +kernel)
private def weave283 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,769⟩
  | 9 => ⟨2,769⟩
  | 10 => ⟨3,12801⟩
  | 11 => ⟨4,217601⟩
  | 15 => ⟨3,17153⟩
  | 16 => ⟨3,17153⟩
  | 17 => ⟨4,274945⟩
  | 20 => ⟨2,1537⟩
  | 21 => ⟨2,1537⟩
  | 22 => ⟨3,25857⟩
  | 23 => ⟨4,414209⟩
  | 38 => ⟨2,259⟩
  | 39 => ⟨2,259⟩
  | 40 => ⟨3,4611⟩
  | 41 => ⟨4,75011⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1107⟩
  | 52 => ⟨3,17667⟩
  | 53 => ⟨4,283139⟩
  | 56 => ⟨2,1539⟩
  | 57 => ⟨2,1539⟩
  | 58 => ⟨3,25859⟩
  | 59 => ⟨4,414211⟩
  | 75 => ⟨3,4148⟩
  | 76 => ⟨3,4148⟩
  | 77 => ⟨4,73780⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,852⟩
  | 82 => ⟨3,12372⟩
  | 83 => ⟨4,204884⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,24628⟩
  | 95 => ⟨4,413748⟩
  | 110 => ⟨2,262⟩
  | 111 => ⟨2,262⟩
  | 112 => ⟨3,4614⟩
  | 113 => ⟨4,74502⟩
  | 116 => ⟨2,774⟩
  | 117 => ⟨2,774⟩
  | 118 => ⟨3,12806⟩
  | 119 => ⟨4,205062⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,17158⟩
  | 125 => ⟨4,274950⟩
  | _ => ⟨0,0⟩
theorem value283 : Target.{u} 7 10141282173668599870119949369582 10141282173668599870119949369582 :=
  of_rule r179 (C28Q7Pressure.specialCP r179) (C28LongRuleMono.from_mask r179 ready179 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141282173668599870119949369582 r179 (by decide +kernel) (by decide +kernel)
      false weave283 (by decide +kernel))
private def r192 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(4,6),30370203216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready192 : r192.valid (C28ChordBounds.chord 10141282176029774103805769809954)=true :=
  C28LongCover.complete r192 (C28ChordBounds.chord 10141282176029774103805769809954) (by decide +kernel) (C28LongCover.check_sound r192 (by decide +kernel))
theorem value192 : Target.{u} 7 10141282176029774104355525623970 10141436918534684776889888014498 :=
  C28LongNumeric.leaf r192 (by decide) (by decide) ready192 (by decide +kernel) (by decide +kernel)
private def r193 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),30370203216⟩],[]⟩
private theorem ready193 : r193.valid (C28ChordBounds.chord 10141282176029774103805769809958)=true :=
  C28LongCover.complete r193 (C28ChordBounds.chord 10141282176029774103805769809958) (by decide +kernel) (C28LongCover.check_sound r193 (by decide +kernel))
theorem value193 : Target.{u} 7 10141282176029774104355525623974 10141436918534684776889888014502 :=
  C28LongNumeric.leaf r193 (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
private def r201 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,3),31694603136⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,7),32282662416⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready201 : r201.valid (C28ChordBounds.chord 10141282173668590862370943008770)=true :=
  C28LongCover.complete r201 (C28ChordBounds.chord 10141282173668590862370943008770) (by decide +kernel) (C28LongCover.check_sound r201 (by decide +kernel))
theorem value201 : Target.{u} 7 10141282173668590862370943008770 10141436918534693783608110612678 :=
  C28LongNumeric.leaf r201 (by decide) (by decide) ready201 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
