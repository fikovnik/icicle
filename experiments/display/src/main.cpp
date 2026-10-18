#include <Arduino.h>
#include <SPI.h>

const uint8_t PIN_DC = D0;
const uint8_t PIN_CS = D8;
const uint32_t SPI_HZ = 4000000;

const uint16_t RED = 0xF800, GREEN = 0x07E0, BLUE = 0x001F;
const uint16_t COLORS[] = {RED, GREEN, BLUE};
const char *NAMES[] = {"red", "green", "blue"};

void send(bool data, uint8_t b) {
  digitalWrite(PIN_DC, data ? HIGH : LOW);
  digitalWrite(PIN_CS, LOW);
  SPI.transfer(b);
  digitalWrite(PIN_CS, HIGH);
}
void cmd(uint8_t c) { send(false, c); }
void dat(uint8_t d) { send(true, d); }

void fill(uint16_t color) {
  cmd(0x2A); dat(0); dat(0); dat(1); dat(0x3F);
  cmd(0x2B); dat(0); dat(0); dat(0); dat(0xEF);
  cmd(0x2C);
  for (uint32_t i = 0; i < 320UL * 240; i++) {
    dat(color >> 8);
    dat(color & 0xFF);
    if ((i & 1023) == 0) yield();
  }
}

void setup() {
  Serial.begin(115200);
  pinMode(PIN_CS, OUTPUT);
  digitalWrite(PIN_CS, HIGH);
  pinMode(PIN_DC, OUTPUT);
  SPI.begin();
  SPI.beginTransaction(SPISettings(SPI_HZ, MSBFIRST, SPI_MODE0));
  delay(200);
  Serial.println("\nILI9341 test");

  cmd(0x01); delay(150);
  cmd(0x11); delay(150);
  cmd(0x36); dat(0x28);
  cmd(0x3A); dat(0x55);
  cmd(0x29); delay(50);
}

uint8_t colorIndex = 0;

void loop() {
  Serial.printf("fill %s\n", NAMES[colorIndex]);
  fill(COLORS[colorIndex]);
  colorIndex = (colorIndex + 1) % 3;
  delay(1000);
}
