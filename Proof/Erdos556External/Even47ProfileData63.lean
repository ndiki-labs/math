module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 63. -/
namespace Erdos556External.Even47ProfileData63

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<251 then
    if s<125 then
      if s<62 then
        if s<31 then
          if s<15 then
            if s<7 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<5 then
                  3+3*(s-3)
                else
                  10+5*(s-5)
            else
              if s<11 then
                if s<9 then
                  21+7*(s-7)
                else
                  36+9*(s-9)
              else
                if s<13 then
                  55+11*(s-11)
                else
                  78+13*(s-13)
          else
            if s<23 then
              if s<19 then
                if s<17 then
                  105+15*(s-15)
                else
                  136+17*(s-17)
              else
                if s<21 then
                  171+19*(s-19)
                else
                  210+21*(s-21)
            else
              if s<27 then
                if s<25 then
                  253+23*(s-23)
                else
                  300+25*(s-25)
              else
                if s<29 then
                  351+27*(s-27)
                else
                  406+29*(s-29)
        else
          if s<46 then
            if s<38 then
              if s<34 then
                if s<32 then
                  465
                else
                  496+32*(s-32)
              else
                if s<36 then
                  561+34*(s-34)
                else
                  630+36*(s-36)
            else
              if s<42 then
                if s<40 then
                  703+38*(s-38)
                else
                  780+40*(s-40)
              else
                if s<44 then
                  861+42*(s-42)
                else
                  946+44*(s-44)
          else
            if s<54 then
              if s<50 then
                if s<48 then
                  1035+46*(s-46)
                else
                  1128+48*(s-48)
              else
                if s<52 then
                  1225+50*(s-50)
                else
                  1326+52*(s-52)
            else
              if s<58 then
                if s<56 then
                  1431+54*(s-54)
                else
                  1540+56*(s-56)
              else
                if s<60 then
                  1653+58*(s-58)
                else
                  1770+60*(s-60)
      else
        if s<93 then
          if s<77 then
            if s<69 then
              if s<65 then
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
              else
                if s<67 then
                  2080+65*(s-65)
                else
                  2211+67*(s-67)
            else
              if s<73 then
                if s<71 then
                  2346+69*(s-69)
                else
                  2485+71*(s-71)
              else
                if s<75 then
                  2628+73*(s-73)
                else
                  2775+75*(s-75)
          else
            if s<85 then
              if s<81 then
                if s<79 then
                  2926+77*(s-77)
                else
                  3081+79*(s-79)
              else
                if s<83 then
                  3240+81*(s-81)
                else
                  3403+83*(s-83)
            else
              if s<89 then
                if s<87 then
                  3570+85*(s-85)
                else
                  3741+87*(s-87)
              else
                if s<91 then
                  3916+89*(s-89)
                else
                  4095+91*(s-91)
        else
          if s<109 then
            if s<101 then
              if s<97 then
                if s<95 then
                  4278+93*(s-93)
                else
                  4465+95*(s-95)
              else
                if s<99 then
                  4656+97*(s-97)
                else
                  4851+99*(s-99)
            else
              if s<105 then
                if s<103 then
                  5050+101*(s-101)
                else
                  5253+103*(s-103)
              else
                if s<107 then
                  5460+105*(s-105)
                else
                  5671+107*(s-107)
          else
            if s<117 then
              if s<113 then
                if s<111 then
                  5886+109*(s-109)
                else
                  6105+111*(s-111)
              else
                if s<115 then
                  6328+113*(s-113)
                else
                  6555+115*(s-115)
            else
              if s<121 then
                if s<119 then
                  6786+117*(s-117)
                else
                  7021+119*(s-119)
              else
                if s<123 then
                  7260+121*(s-121)
                else
                  7503+123*(s-123)
    else
      if s<188 then
        if s<156 then
          if s<140 then
            if s<132 then
              if s<128 then
                if s<126 then
                  7750
                else
                  7751+2*(s-126)
              else
                if s<130 then
                  7756+4*(s-128)
                else
                  7765+6*(s-130)
            else
              if s<136 then
                if s<134 then
                  7778+8*(s-132)
                else
                  7795+10*(s-134)
              else
                if s<138 then
                  7816+12*(s-136)
                else
                  7841+14*(s-138)
          else
            if s<148 then
              if s<144 then
                if s<142 then
                  7870+16*(s-140)
                else
                  7903+18*(s-142)
              else
                if s<146 then
                  7940+20*(s-144)
                else
                  7981+22*(s-146)
            else
              if s<152 then
                if s<150 then
                  8026+24*(s-148)
                else
                  8075+26*(s-150)
              else
                if s<154 then
                  8128+28*(s-152)
                else
                  8185+30*(s-154)
        else
          if s<172 then
            if s<164 then
              if s<160 then
                if s<158 then
                  8246+32*(s-156)
                else
                  8311+34*(s-158)
              else
                if s<162 then
                  8380+36*(s-160)
                else
                  8453+38*(s-162)
            else
              if s<168 then
                if s<166 then
                  8530+40*(s-164)
                else
                  8611+42*(s-166)
              else
                if s<170 then
                  8696+44*(s-168)
                else
                  8785+46*(s-170)
          else
            if s<180 then
              if s<176 then
                if s<174 then
                  8878+48*(s-172)
                else
                  8975+50*(s-174)
              else
                if s<178 then
                  9076+52*(s-176)
                else
                  9181+54*(s-178)
            else
              if s<184 then
                if s<182 then
                  9290+56*(s-180)
                else
                  9403+58*(s-182)
              else
                if s<186 then
                  9520+60*(s-184)
                else
                  9641+62*(s-186)
      else
        if s<219 then
          if s<203 then
            if s<195 then
              if s<191 then
                if s<189 then
                  9766
                else
                  9830+65*(s-189)
              else
                if s<193 then
                  9961+67*(s-191)
                else
                  10096+69*(s-193)
            else
              if s<199 then
                if s<197 then
                  10235+71*(s-195)
                else
                  10378+73*(s-197)
              else
                if s<201 then
                  10525+75*(s-199)
                else
                  10676+77*(s-201)
          else
            if s<211 then
              if s<207 then
                if s<205 then
                  10831+79*(s-203)
                else
                  10990+81*(s-205)
              else
                if s<209 then
                  11153+83*(s-207)
                else
                  11320+85*(s-209)
            else
              if s<215 then
                if s<213 then
                  11491+87*(s-211)
                else
                  11666+89*(s-213)
              else
                if s<217 then
                  11845+91*(s-215)
                else
                  12028+93*(s-217)
        else
          if s<235 then
            if s<227 then
              if s<223 then
                if s<221 then
                  12215+95*(s-219)
                else
                  12406+97*(s-221)
              else
                if s<225 then
                  12601+99*(s-223)
                else
                  12800+101*(s-225)
            else
              if s<231 then
                if s<229 then
                  13003+103*(s-227)
                else
                  13210+105*(s-229)
              else
                if s<233 then
                  13421+107*(s-231)
                else
                  13636+109*(s-233)
          else
            if s<243 then
              if s<239 then
                if s<237 then
                  13855+111*(s-235)
                else
                  14078+113*(s-237)
              else
                if s<241 then
                  14305+115*(s-239)
                else
                  14536+117*(s-241)
            else
              if s<247 then
                if s<245 then
                  14771+119*(s-243)
                else
                  15010+121*(s-245)
              else
                if s<249 then
                  15253+123*(s-247)
                else
                  15500+125*(s-249)
  else
    if s<376 then
      if s<313 then
        if s<282 then
          if s<266 then
            if s<258 then
              if s<254 then
                if s<252 then
                  15851
                else
                  15919+69*(s-252)
              else
                if s<256 then
                  16057+69*(s-254)
                else
                  16195+70*(s-256)
            else
              if s<262 then
                if s<260 then
                  16335+70*(s-258)
                else
                  16475+71*(s-260)
              else
                if s<264 then
                  16617+71*(s-262)
                else
                  16759+72*(s-264)
          else
            if s<274 then
              if s<270 then
                if s<268 then
                  16903+72*(s-266)
                else
                  17047+73*(s-268)
              else
                if s<272 then
                  17193+73*(s-270)
                else
                  17339+74*(s-272)
            else
              if s<278 then
                if s<276 then
                  17487+74*(s-274)
                else
                  17635+75*(s-276)
              else
                if s<280 then
                  17785+75*(s-278)
                else
                  17935+76*(s-280)
        else
          if s<297 then
            if s<289 then
              if s<285 then
                18087+76*(s-282)
              else
                18316+77*(s-285)
            else
              if s<293 then
                18625+78*(s-289)
              else
                18938+79*(s-293)
          else
            if s<305 then
              if s<301 then
                19255+80*(s-297)
              else
                19576+81*(s-301)
            else
              if s<309 then
                19901+82*(s-305)
              else
                20230+83*(s-309)
      else
        if s<344 then
          if s<328 then
            if s<320 then
              if s<316 then
                20563+84*(s-313)
              else
                20815+85*(s-316)
            else
              if s<324 then
                21155+86*(s-320)
              else
                21499+87*(s-324)
          else
            if s<336 then
              if s<332 then
                21847+88*(s-328)
              else
                22199+89*(s-332)
            else
              if s<340 then
                22555+90*(s-336)
              else
                22915+91*(s-340)
        else
          if s<360 then
            if s<352 then
              if s<348 then
                23279+92*(s-344)
              else
                23647+93*(s-348)
            else
              if s<356 then
                24019+94*(s-352)
              else
                24395+95*(s-356)
          else
            if s<368 then
              if s<364 then
                24775+96*(s-360)
              else
                25159+97*(s-364)
            else
              if s<372 then
                25547+98*(s-368)
              else
                25939+99*(s-372)
    else
      if s<439 then
        if s<407 then
          if s<391 then
            if s<383 then
              if s<379 then
                26335+100*(s-376)
              else
                if s<381 then
                  26635+100*(s-379)
                else
                  26836+101*(s-381)
            else
              if s<387 then
                if s<385 then
                  27038+101*(s-383)
                else
                  27241+102*(s-385)
              else
                if s<389 then
                  27445+102*(s-387)
                else
                  27650+103*(s-389)
          else
            if s<399 then
              if s<395 then
                if s<393 then
                  27856+103*(s-391)
                else
                  28063+104*(s-393)
              else
                if s<397 then
                  28271+104*(s-395)
                else
                  28480+105*(s-397)
            else
              if s<403 then
                if s<401 then
                  28690+105*(s-399)
                else
                  28901+106*(s-401)
              else
                if s<405 then
                  29113+106*(s-403)
                else
                  29326+107*(s-405)
        else
          if s<423 then
            if s<415 then
              if s<411 then
                if s<409 then
                  29540+107*(s-407)
                else
                  29755+108*(s-409)
              else
                if s<413 then
                  29971+108*(s-411)
                else
                  30188+109*(s-413)
            else
              if s<419 then
                if s<417 then
                  30406+109*(s-415)
                else
                  30625+110*(s-417)
              else
                if s<421 then
                  30845+110*(s-419)
                else
                  31066+111*(s-421)
          else
            if s<431 then
              if s<427 then
                if s<425 then
                  31288+111*(s-423)
                else
                  31511+112*(s-425)
              else
                if s<429 then
                  31735+112*(s-427)
                else
                  31960+113*(s-429)
            else
              if s<435 then
                if s<433 then
                  32186+113*(s-431)
                else
                  32413+114*(s-433)
              else
                if s<437 then
                  32641+114*(s-435)
                else
                  32870+115*(s-437)
      else
        if s<470 then
          if s<454 then
            if s<446 then
              if s<442 then
                if s<440 then
                  33100
                else
                  33215+116*(s-440)
              else
                if s<444 then
                  33447+116*(s-442)
                else
                  33679+117*(s-444)
            else
              if s<450 then
                if s<448 then
                  33913+117*(s-446)
                else
                  34147+118*(s-448)
              else
                if s<452 then
                  34383+118*(s-450)
                else
                  34619+119*(s-452)
          else
            if s<462 then
              if s<458 then
                if s<456 then
                  34857+119*(s-454)
                else
                  35095+120*(s-456)
              else
                if s<460 then
                  35335+120*(s-458)
                else
                  35575+121*(s-460)
            else
              if s<466 then
                if s<464 then
                  35817+121*(s-462)
                else
                  36059+122*(s-464)
              else
                if s<468 then
                  36303+122*(s-466)
                else
                  36547+123*(s-468)
        else
          if s<486 then
            if s<478 then
              if s<474 then
                if s<472 then
                  36793+123*(s-470)
                else
                  37039+124*(s-472)
              else
                if s<476 then
                  37287+124*(s-474)
                else
                  37535+125*(s-476)
            else
              if s<482 then
                if s<480 then
                  37785+125*(s-478)
                else
                  38035+126*(s-480)
              else
                if s<484 then
                  38287+126*(s-482)
                else
                  38539+127*(s-484)
          else
            if s<494 then
              if s<490 then
                if s<488 then
                  38793+127*(s-486)
                else
                  39047+128*(s-488)
              else
                if s<492 then
                  39303+128*(s-490)
                else
                  39559+129*(s-492)
            else
              if s<498 then
                if s<496 then
                  39817+129*(s-494)
                else
                  40075+130*(s-496)
              else
                if s<500 then
                  40335+130*(s-498)
                else
                  40595+139*(s-500)

private theorem slice_0 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 502 32 (row 63 values) 15=true := by decide +kernel

private theorem rows : (List.range (order 63+1)).all (row 63 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<16 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15

theorem profile : Nonempty (Profile 63) :=
  profile_from_rows 63 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData63
