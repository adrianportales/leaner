import { meters } from "./units.js";

export function remaining(routeKm: number, traveledM: number) {
  return meters(routeKm) - traveledM;
}
