module
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r2 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,6),1985225488,3,6⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready2 : r2.valid (C28ChordBounds.chord 10141282173668590862302219862018)=true :=
  C28LongCover.complete r2 (C28ChordBounds.chord 10141282173668590862302219862018) (by decide +kernel) (C28LongCover.check_sound r2 (by decide +kernel))
theorem value2 : Target.{u} 7 10141282173668590862302219862018 10141282174849191490768650109026 :=
  C26LongNumeric.leaf r2 (by decide) (by decide) ready2 (by decide +kernel) (by decide +kernel)
theorem value19 : Target.{u} 7 10141282173668590862302219862146 10141282174849191490768650109154 :=
  C26LongNumeric.leaf r2 (by decide) (by decide) ready2 (by decide +kernel) (by decide +kernel)
private def r5 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31811777616⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready5 : r5.valid (C28ChordBounds.chord 10141282173668590862233500385314)=true :=
  C28LongCover.complete r5 (C28ChordBounds.chord 10141282173668590862233500385314) (by decide +kernel) (C28LongCover.check_sound r5 (by decide +kernel))
theorem value5 : Target.{u} 7 10141436916173501534767862775842 10141436916173510542585601196130 :=
  C26LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
theorem value13 : Target.{u} 7 10141282173668590862233500385318 10141436917354102163303012499558 :=
  C26LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
theorem value18 : Target.{u} 7 10141282173668590862233500385442 10141282174849191490699930632418 :=
  C26LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
theorem value22 : Target.{u} 7 10141436916173501534767862775970 10141436916173510542516881719522 :=
  C26LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
theorem value37 : Target.{u} 7 10141282173668590862233500385446 10141436917354102163303012499686 :=
  C26LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
theorem value266 : Target.{u} 7 10141282173668590862233500385322 10141436918534711797800453800174 :=
  C26LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
private def r6 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(3,6),31480885776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩,⟨[⟨(2,6),1969500688,2,5⟩],[]⟩]⟩
private theorem ready6 : r6.valid (C28ChordBounds.chord 10141436917354093155485273554946)=true :=
  C28LongCover.complete r6 (C28ChordBounds.chord 10141436917354093155485273554946) (by decide +kernel) (C28LongCover.check_sound r6 (by decide +kernel))
theorem value6 : Target.{u} 7 10141436917354093155485273554946 10141436917354102163303012499554 :=
  C26LongNumeric.leaf r6 (by decide) (by decide) ready6 (by decide +kernel) (by decide +kernel)
theorem value25 : Target.{u} 7 10141436917354093155485273555074 10141436917354102163303012499682 :=
  C26LongNumeric.leaf r6 (by decide) (by decide) ready6 (by decide +kernel) (by decide +kernel)
private def r9 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),30656583696⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩]⟩
private theorem ready9 : r9.valid (C28ChordBounds.chord 10141282174849182483500666978306)=true :=
  C28LongCover.complete r9 (C28ChordBounds.chord 10141282174849182483500666978306) (by decide +kernel) (C28LongCover.check_sound r9 (by decide +kernel))
theorem value9 : Target.{u} 7 10141282174849182483500666978310 10141436917354093156103757234278 :=
  C26LongNumeric.leaf r9 (by decide) (by decide) ready9 (by decide +kernel) (by decide +kernel)
theorem value33 : Target.{u} 7 10141282174849182483500666978438 10141436917354093156103757234406 :=
  C26LongNumeric.leaf r9 (by decide) (by decide) ready9 (by decide +kernel) (by decide +kernel)
theorem value48 : Target.{u} 7 10141282177210365724935489585154 10141436919715276397538579841190 :=
  C26LongNumeric.leaf r9 (by decide) (by decide) ready9 (by decide +kernel) (by decide +kernel)
private def r10 : Rule 7 := ⟨1,1985229328,4,17185,1,4,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[]⟩
private theorem ready10 : r10.valid (C28ChordBounds.chord 10141282173668599869432754601990)=true :=
  C28LongCover.complete r10 (C28ChordBounds.chord 10141282173668599869432754601990) (by decide +kernel) (C28LongCover.check_sound r10 (by decide +kernel))
theorem value10 : Target.{u} 7 10141282173668599869432754601990 10141436917354102163234292498534 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value34 : Target.{u} 7 10141282173668599869432754602118 10141436917354102163234292498662 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value132 : Target.{u} 7 10141282173668599870119949369510 10141282173668599870119957758182 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value178 : Target.{u} 7 10141436916173510542516872806446 10141436918534693783951695413358 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value183 : Target.{u} 7 10141436916173510542516872806542 10141436918534693783951695413454 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value187 : Target.{u} 7 10141436916173510541967116992686 10141436918534693783401939599598 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value190 : Target.{u} 7 10141282173668599869982510416046 10141282176029783111417333022958 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value196 : Target.{u} 7 10141436916173510542516872806574 10141436918534693783951695413486 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value211 : Target.{u} 7 10141436916173510542104555946030 10141436918534693783539378552942 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value220 : Target.{u} 7 10141436916173510542654311759918 10141436916173510542654311759982 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value225 : Target.{u} 7 10141436916173510542104555946126 10141436918534693783539378553038 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value234 : Target.{u} 7 10141436916173510542654311760014 10141436916173510542654311760078 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value238 : Target.{u} 7 10141282173668599869570193555630 10141282176029783111005016162542 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value243 : Target.{u} 7 10141436916173510542104555946158 10141436918534693783539378553070 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value250 : Target.{u} 7 10141282173668599870119949369518 10141282173668599870119949369582 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value258 : Target.{u} 7 10141436916173510542654311760046 10141436916173510542654311760110 :=
  C26LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
private def r11 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(0,4),1985167888,0,3⟩],[]⟩]⟩
private theorem ready11 : r11.valid (C28ChordBounds.chord 10141282173668599869501474078722)=true :=
  C28LongCover.complete r11 (C28ChordBounds.chord 10141282173668599869501474078722) (by decide +kernel) (C28LongCover.check_sound r11 (by decide +kernel))
theorem value11 : Target.{u} 7 10141282173668599869501474078726 10141436917354102163303011975270 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value16 : Target.{u} 7 10141282173668599869501474078850 10141282174849191490768649584866 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value24 : Target.{u} 7 10141436916173510542035836469378 10141436916173510542585601196258 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value35 : Target.{u} 7 10141282173668599869501474078854 10141436917354102163303011975398 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value71 : Target.{u} 7 10141436916173510542173275422758 10141436916173510542173283811430 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value79 : Target.{u} 7 10141436916173510542173275422854 10141436916173510542173283811526 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value86 : Target.{u} 7 10141436916173510542173275422882 10141436916173510542173283811554 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value89 : Target.{u} 7 10141282173668599869638913032358 10141282173668599869638921421030 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value92 : Target.{u} 7 10141436916173510542173275422886 10141436916173510542173283811558 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value102 : Target.{u} 7 10141436916173510542723031236614 10141436916173510542723039625286 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value106 : Target.{u} 7 10141436916173510542723031236738 10141436916173510542723039625410 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value109 : Target.{u} 7 10141282173668599870188668846214 10141282173668599870188677234886 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value112 : Target.{u} 7 10141436916173510542723031236742 10141436916173510542723039625414 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value116 : Target.{u} 7 10141436916173510542723031236642 10141436916173510542723039625314 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value119 : Target.{u} 7 10141282173668599870188668846118 10141282173668599870188677234790 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value122 : Target.{u} 7 10141436916173510542723031236646 10141436916173510542723039625318 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value125 : Target.{u} 7 10141282173668599870188668846242 10141282173668599870188677234914 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value129 : Target.{u} 7 10141436916173510542723031236770 10141436916173510542723039625442 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value133 : Target.{u} 7 10141282173668599870188668846246 10141282173668599870188677234918 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value136 : Target.{u} 7 10141436916173510542723031236774 10141436916173510542723039625446 :=
  C26LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
private def r12 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993376⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,5),1985229088,2,5⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready12 : r12.valid (C28ChordBounds.chord 10141282173668590862233500385286)=true :=
  C28LongCover.complete r12 (C28ChordBounds.chord 10141282173668590862233500385286) (by decide +kernel) (C28LongCover.check_sound r12 (by decide +kernel))
theorem value12 : Target.{u} 7 10141282173668590862233500385286 10141436917354102163303012499526 :=
  C26LongNumeric.leaf r12 (by decide) (by decide) ready12 (by decide +kernel) (by decide +kernel)
theorem value36 : Target.{u} 7 10141282173668590862233500385414 10141436917354102163303012499654 :=
  C26LongNumeric.leaf r12 (by decide) (by decide) ready12 (by decide +kernel) (by decide +kernel)
theorem value265 : Target.{u} 7 10141282173668590862233500385294 10141436918534711797800453800142 :=
  C26LongNumeric.leaf r12 (by decide) (by decide) ready12 (by decide +kernel) (by decide +kernel)
private def r23 : Rule 7 := ⟨1,1985229328,4,25923,3,6,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready23 : r23.valid (C28ChordBounds.chord 10141436916173501534836581728258)=true :=
  C28LongCover.complete r23 (C28ChordBounds.chord 10141436916173501534836581728258) (by decide +kernel) (C28LongCover.check_sound r23 (by decide +kernel))
theorem value23 : Target.{u} 7 10141436916173501534836581728386 10141436916173501535386346455266 :=
  C26LongNumeric.leaf r23 (by decide) (by decide) ready23 (by decide +kernel) (by decide +kernel)
theorem value47 : Target.{u} 7 10141436918534684776821160149126 10141436918534684776821168537766 :=
  C26LongNumeric.leaf r23 (by decide) (by decide) ready23 (by decide +kernel) (by decide +kernel)
theorem value91 : Target.{u} 7 10141436916173501534974020681894 10141436916173501534974029070566 :=
  C26LongNumeric.leaf r23 (by decide) (by decide) ready23 (by decide +kernel) (by decide +kernel)
theorem value128 : Target.{u} 7 10141436916173501535523776495778 10141436916173501535523784884450 :=
  C26LongNumeric.leaf r23 (by decide) (by decide) ready23 (by decide +kernel) (by decide +kernel)
theorem value142 : Target.{u} 7 10141436918534684776958599102594 10141436918534684776958607491234 :=
  C26LongNumeric.leaf r23 (by decide) (by decide) ready23 (by decide +kernel) (by decide +kernel)
private def r28 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31745775696⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready28 : r28.valid (C28ChordBounds.chord 10141282174849182482950911164454)=true :=
  C28LongCover.complete r28 (C28ChordBounds.chord 10141282174849182482950911164454) (by decide +kernel) (C28LongCover.check_sound r28 (by decide +kernel))
theorem value28 : Target.{u} 7 10141282174849182482950911164582 10141436917354093155554001420518 :=
  C26LongNumeric.leaf r28 (by decide) (by decide) ready28 (by decide +kernel) (by decide +kernel)
private def r32 : Rule 7 := ⟨1,1985229328,4,25923,3,6,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),30371186256⟩,⟨(4,5),31767933456⟩,⟨(4,6),30370203216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready32 : r32.valid (C28ChordBounds.chord 10141282173668590862302227726370)=true :=
  C28LongCover.complete r32 (C28ChordBounds.chord 10141282173668590862302227726370) (by decide +kernel) (C28LongCover.check_sound r32 (by decide +kernel))
theorem value32 : Target.{u} 7 10141282173668590862851983540390 10141436916173501535386345930982 :=
  C26LongNumeric.leaf r32 (by decide) (by decide) ready32 (by decide +kernel) (by decide +kernel)
theorem value95 : Target.{u} 7 10141282176029774103874489286818 10141436918534684776408851677350 :=
  C26LongNumeric.leaf r32 (by decide) (by decide) ready32 (by decide +kernel) (by decide +kernel)
theorem value146 : Target.{u} 7 10141282176029774104424245100710 10141282176029774104424245100710 :=
  C26LongNumeric.leaf r32 (by decide) (by decide) ready32 (by decide +kernel) (by decide +kernel)
private def r42 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31745775696⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready42 : r42.valid (C28ChordBounds.chord 10141282174849182483019630641186)=true :=
  C28LongCover.complete r42 (C28ChordBounds.chord 10141282174849182483019630641186) (by decide +kernel) (C28LongCover.check_sound r42 (by decide +kernel))
theorem value42 : Target.{u} 7 10141282177210365724454453248162 10141436919715276396988824027302 :=
  C26LongNumeric.leaf r42 (by decide) (by decide) ready42 (by decide +kernel) (by decide +kernel)
private def r49 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31229223696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(3,5),1,31198642704⟩,⟨(2,5),(4,6),2,509294945040⟩,⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready49 : r49.valid (C28ChordBounds.chord 10141282176029774103668322992130)=true :=
  C28LongCover.complete r49 (C28ChordBounds.chord 10141282176029774103668322992130) (by decide +kernel) (C28LongCover.check_sound r49 (by decide +kernel))
theorem value49 : Target.{u} 7 10141282176029774103668322992130 10141436919715276397538580365478 :=
  C26LongNumeric.leaf r49 (by decide) (by decide) ready49 (by decide +kernel) (by decide +kernel)
theorem value263 : Target.{u} 7 10141282176029774103668322992138 10141436918534693783401944318154 :=
  C26LongNumeric.leaf r49 (by decide) (by decide) ready49 (by decide +kernel) (by decide +kernel)
theorem value329 : Target.{u} 7 10141282176029774103668325089282 10141436919715339447452334555362 :=
  C26LongNumeric.leaf r49 (by decide) (by decide) ready49 (by decide +kernel) (by decide +kernel)
private def r50 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31191041376⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(2,5),2,508301625360⟩,⟨(1,4),(3,5),2,500382799200⟩,⟨(2,5),(3,5),1,31198642704⟩]⟩]⟩
private theorem ready50 : r50.valid (C28ChordBounds.chord 10141282176029774103668322467906)=true :=
  C28LongCover.complete r50 (C28ChordBounds.chord 10141282176029774103668322467906) (by decide +kernel) (C28LongCover.check_sound r50 (by decide +kernel))
theorem value50 : Target.{u} 7 10141282176029774103668322467906 10141436919715276397538580365542 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
theorem value59 : Target.{u} 7 10141282176029792118066831949890 10141282177210392746533258526946 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
theorem value73 : Target.{u} 7 10141282176029774103805761421410 10141436918534684776408851677286 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
theorem value81 : Target.{u} 7 10141282176029774103805761421506 10141436918534684776408851677382 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
theorem value96 : Target.{u} 7 10141282176029774103805761421538 10141436918534684776408851677414 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
theorem value149 : Target.{u} 7 10141282176029774104355517235266 10141436918534693784157862232294 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
theorem value249 : Target.{u} 7 10141282176029774104355517235438 10141282176029774104355517235438 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
private def r51 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,5),(3,5),1,31198642704⟩]⟩]⟩
private theorem ready51 : r51.valid (C28ChordBounds.chord 10141282176029783110867577208834)=true :=
  C28LongCover.complete r51 (C28ChordBounds.chord 10141282176029783110867577208834) (by decide +kernel) (C28LongCover.check_sound r51 (by decide +kernel))
theorem value51 : Target.{u} 7 10141282176029783110867577208834 10141436919715285404737835106534 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value66 : Target.{u} 7 10141282176029783111005016162306 10141436918534693783608106418246 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value74 : Target.{u} 7 10141282176029783111005016162338 10141436918534693783608106418278 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value82 : Target.{u} 7 10141282176029783111005016162434 10141436918534693783608106418374 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value97 : Target.{u} 7 10141282176029783111005016162466 10141436918534693783608106418406 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value148 : Target.{u} 7 10141282176029783111554771976194 10141436918534693784157862232230 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value207 : Target.{u} 7 10141436918534693784089134366734 10141436918534693784089134366798 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value215 : Target.{u} 7 10141282176029783111554771976238 10141282176029783111554771976302 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value221 : Target.{u} 7 10141436918534693784089134366766 10141436918534693784089134366830 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value229 : Target.{u} 7 10141282176029783111554771976334 10141282176029783111554771976398 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value235 : Target.{u} 7 10141436918534693784089134366862 10141436918534693784089134366926 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value241 : Target.{u} 7 10141436918534693783539378553002 10141436918534693783539378553066 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value251 : Target.{u} 7 10141282176029783111554771976366 10141282176029783111554771976430 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value254 : Target.{u} 7 10141436918534693784089134366890 10141436918534693784089134366890 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value259 : Target.{u} 7 10141436918534693784089134366894 10141436918534693784089134366958 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
theorem value290 : Target.{u} 7 10141282176029819139664596172802 10141436918534747827284676968686 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
private def r52 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,7),1985229328,4,7⟩],[⟨(0,3),(4,7),2,520855036800⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready52 : r52.valid (C28ChordBounds.chord 10141282173668590862233504055298)=true :=
  C28LongCover.complete r52 (C28ChordBounds.chord 10141282173668590862233504055298) (by decide +kernel) (C28LongCover.check_sound r52 (by decide +kernel))
theorem value52 : Target.{u} 7 10141282173668590862233504055298 10141282177210365724935502692578 :=
  C26LongNumeric.leaf r52 (by decide) (by decide) ready52 (by decide +kernel) (by decide +kernel)
theorem value197 : Target.{u} 7 10141282173668590862233504055306 10141436918534693783951699607758 :=
  C26LongNumeric.leaf r52 (by decide) (by decide) ready52 (by decide +kernel) (by decide +kernel)
private def r53 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31694476416⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩]⟩
private theorem ready53 : r53.valid (C28ChordBounds.chord 10141282173668599869432758796290)=true :=
  C28LongCover.complete r53 (C28ChordBounds.chord 10141282173668599869432758796290) (by decide +kernel) (C28LongCover.check_sound r53 (by decide +kernel))
theorem value53 : Target.{u} 7 10141282173668599869432758796290 10141282177210374732134757433570 :=
  C26LongNumeric.leaf r53 (by decide) (by decide) ready53 (by decide +kernel) (by decide +kernel)
private def r54 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,7),32264967696⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready54 : r54.valid (C28ChordBounds.chord 10141282173668590862302223532034)=true :=
  C28LongCover.complete r54 (C28ChordBounds.chord 10141282173668590862302223532034) (by decide +kernel) (C28LongCover.check_sound r54 (by decide +kernel))
theorem value54 : Target.{u} 7 10141282173668590862302223532034 10141282177210374732203476910306 :=
  C26LongNumeric.leaf r54 (by decide) (by decide) ready54 (by decide +kernel) (by decide +kernel)
private def r55 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31700894496⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready55 : r55.valid (C28ChordBounds.chord 10141282173668590862233504055302)=true :=
  C28LongCover.complete r55 (C28ChordBounds.chord 10141282173668590862233504055302) (by decide +kernel) (C28LongCover.check_sound r55 (by decide +kernel))
theorem value55 : Target.{u} 7 10141282173668590862233504055302 10141282177210374732203476910310 :=
  C26LongNumeric.leaf r55 (by decide) (by decide) ready55 (by decide +kernel) (by decide +kernel)
private def r56 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),31477368336⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩]⟩
private theorem ready56 : r56.valid (C28ChordBounds.chord 10141436916173501534767866445826)=true :=
  C28LongCover.complete r56 (C28ChordBounds.chord 10141436916173501534767866445826) (by decide +kernel) (C28LongCover.check_sound r56 (by decide +kernel))
theorem value56 : Target.{u} 7 10141436916173501534767866445826 10141436919715285404737839300838 :=
  C26LongNumeric.leaf r56 (by decide) (by decide) ready56 (by decide +kernel) (by decide +kernel)
private def r57 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready57 : r57.valid (C28ChordBounds.chord 10141282173668608876632009342978)=true :=
  C28LongCover.complete r57 (C28ChordBounds.chord 10141282173668608876632009342978) (by decide +kernel) (C28LongCover.check_sound r57 (by decide +kernel))
theorem value57 : Target.{u} 7 10141282173668608876632009342978 10141282174849209505098435920098 :=
  C26LongNumeric.leaf r57 (by decide) (by decide) ready57 (by decide +kernel) (by decide +kernel)
theorem value58 : Target.{u} 7 10141282176029792118066831949826 10141282177210392746533258526882 :=
  C26LongNumeric.leaf r57 (by decide) (by decide) ready57 (by decide +kernel) (by decide +kernel)
theorem value199 : Target.{u} 7 10141282173668608876632009342986 10141282176029801125815846699242 :=
  C26LongNumeric.leaf r57 (by decide) (by decide) ready57 (by decide +kernel) (by decide +kernel)
theorem value264 : Target.{u} 7 10141282173668608876632009867274 10141436918534711797800453800138 :=
  C26LongNumeric.leaf r57 (by decide) (by decide) ready57 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long7
